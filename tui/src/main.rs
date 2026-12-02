//! Lean Atlas: the terminal app.
//!
//! It starts the Lean script (`lean/Atlas.lean`) in the project with `lake env lean --run`,
//! keeps it running, and asks it about the declarations the reader opens.

use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Arc, Mutex};

use ratatui::backend::TestBackend;
use ratatui::crossterm::event::{
    self, DisableMouseCapture, EnableMouseCapture, Event, KeyCode, KeyEvent, KeyEventKind,
    KeyModifiers, MouseButton, MouseEvent, MouseEventKind,
};
use ratatui::crossterm::execute;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Paragraph};
use ratatui::{Frame, Terminal};
use serde_json::{json, Value};

/// The Lean script, carried in the program and written out when it starts.
const SCRIPT: &str = include_str!("../../lean/Atlas.lean");

// ---------------------------------------------------------------------------------------
// The Lean side

struct Server {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    /// What the script wrote to standard error.
    notes: Arc<Mutex<Vec<String>>>,
    next: u64,
}

impl Server {
    fn start(root: &Path) -> Result<Server, String> {
        let home = std::env::var("HOME").unwrap_or_else(|_| ".".into());
        let cache = std::env::var("XDG_CACHE_HOME")
            .map(PathBuf::from)
            .unwrap_or_else(|_| PathBuf::from(home).join(".cache"))
            .join("lean-atlas");
        std::fs::create_dir_all(&cache).map_err(|e| format!("{}: {e}", cache.display()))?;
        let script = cache.join("Atlas.lean");
        std::fs::write(&script, SCRIPT).map_err(|e| format!("{}: {e}", script.display()))?;
        let mut child = Command::new("lake")
            .args(["env", "lean", "--run"])
            .arg(&script)
            .arg("serve")
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("could not run lake: {e}"))?;
        let notes = Arc::new(Mutex::new(Vec::new()));
        let stderr = child.stderr.take().unwrap();
        let sink = notes.clone();
        let reader = std::thread::spawn(move || {
            for line in BufReader::new(stderr).lines().map_while(Result::ok) {
                sink.lock().unwrap().push(line);
            }
        });
        let stdin = child.stdin.take().unwrap();
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        let mut first = String::new();
        let read = stdout.read_line(&mut first).unwrap_or(0);
        if read == 0 {
            let _ = child.wait();
            let _ = reader.join();
            let said = notes.lock().unwrap().join("\n");
            return Err(if said.is_empty() { "the Lean script stopped".into() } else { said });
        }
        if serde_json::from_str::<Value>(&first).is_err() {
            // Not the greeting: Lean could not run the script, and says why on this channel.
            let mut rest = String::new();
            let _ = std::io::Read::read_to_string(&mut stdout, &mut rest);
            return Err(format!("the Lean script did not start:\n{first}{rest}"));
        }
        Ok(Server { child, stdin, stdout, notes, next: 0 })
    }

    fn ask(&mut self, mut request: Value) -> Result<Value, String> {
        self.next += 1;
        request["id"] = json!(self.next);
        writeln!(self.stdin, "{request}").map_err(|e| e.to_string())?;
        self.stdin.flush().map_err(|e| e.to_string())?;
        let mut line = String::new();
        if self.stdout.read_line(&mut line).unwrap_or(0) == 0 {
            return Err("the Lean script stopped".into());
        }
        let mut reply: Value = serde_json::from_str(&line).map_err(|e| e.to_string())?;
        match reply.get("error").and_then(Value::as_str) {
            Some(error) => Err(error.to_string()),
            None => Ok(reply["result"].take()),
        }
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

// ---------------------------------------------------------------------------------------
// Declarations

#[derive(Clone)]
struct Item {
    id: Value,
    name: String,
    kind: String,
    file: String,
    line: u64,
    users: u64,
    depth: u64,
    sorry: bool,
}

fn text(v: &Value, key: &str) -> String {
    v.get(key).and_then(Value::as_str).unwrap_or("").to_string()
}

fn list<'a>(v: &'a Value, key: &str) -> &'a [Value] {
    v.get(key).and_then(Value::as_array).map(Vec::as_slice).unwrap_or(&[])
}

fn item(v: &Value) -> Item {
    Item {
        id: v["id"].clone(),
        name: text(v, "name"),
        kind: text(v, "kind"),
        file: text(v, "file"),
        line: v.get("selectionLine").and_then(Value::as_u64).unwrap_or(0),
        users: v.get("users").and_then(Value::as_u64).unwrap_or(0),
        depth: v.get("depth").and_then(Value::as_u64).unwrap_or(0),
        sorry: v.get("sorryHere").and_then(Value::as_bool).unwrap_or(false),
    }
}

fn is_type(kind: &str) -> bool {
    matches!(kind, "structure" | "inductive" | "constructor" | "recursor")
}

fn tag(kind: &str) -> &'static str {
    match kind {
        "theorem" => "thm ",
        "axiom" => "axm ",
        "def" => "def ",
        "instance" => "inst",
        "opaque" => "opq ",
        "structure" | "inductive" => "type",
        "constructor" => "ctor",
        "recursor" => "rec ",
        _ => "    ",
    }
}

fn kind_style(kind: &str) -> Style {
    let color = match kind {
        "theorem" => Color::Green,
        "axiom" => Color::Red,
        "def" | "instance" | "opaque" => Color::Blue,
        _ => Color::Magenta,
    };
    Style::new().fg(color)
}

fn dim() -> Style {
    Style::new().fg(Color::DarkGray)
}

fn bold() -> Style {
    Style::new().add_modifier(Modifier::BOLD)
}

// ---------------------------------------------------------------------------------------
// The screen: panels of rows, some of which do something when chosen

#[derive(Clone)]
enum Action {
    Open(Value),
    Home,
    Back,
    Forward,
    Search,
    SearchFile(String),
    Editor,
    ToggleOutside,
    Quit,
}

#[derive(Clone)]
enum View {
    Home,
    Search { query: String, kind: usize, file: Option<String> },
    Decl(Value),
}

const KINDS: [&str; 5] = ["everything", "theorems", "definitions", "axioms", "types"];

#[derive(Default)]
struct Row {
    spans: Vec<(String, Style)>,
    action: Option<Action>,
}

impl Row {
    fn plain(s: impl Into<String>) -> Row {
        Row { spans: vec![(s.into(), Style::new())], action: None }
    }
    fn styled(s: impl Into<String>, style: Style) -> Row {
        Row { spans: vec![(s.into(), style)], action: None }
    }
    fn blank() -> Row {
        Row::default()
    }
}

#[derive(Default)]
struct Panel {
    title: String,
    rows: Vec<Row>,
    scroll: usize,
    /// Where the rows were last drawn.
    inner: Rect,
}

struct App {
    server: Server,
    root: PathBuf,
    index: Vec<Item>,
    by_name: HashMap<String, usize>,
    history: Vec<View>,
    pos: usize,
    /// The declaration on screen, as the script described it.
    decl: Option<Value>,
    source: Vec<(u64, String)>,
    show_outside: bool,
    panels: Vec<Panel>,
    /// The panel and the row the keys act on.
    focus: (usize, usize),
    size: (u16, u16),
    header_hits: Vec<(u16, u16, Action)>,
    status: String,
    quit: bool,
}

/// Prose with the line breaks inside its paragraphs taken out; a line that starts a list
/// item, or is indented, stays a line of its own.
fn reflow(s: &str) -> String {
    let mut out = String::new();
    for line in s.lines() {
        let starts_block = line.is_empty()
            || line.starts_with([' ', '\t', '*', '-', '#', '|']);
        if out.is_empty() || starts_block || out.ends_with("\n\n") {
            if !out.is_empty() && !out.ends_with('\n') {
                out.push('\n');
            }
        } else if !out.ends_with('\n') {
            out.push(' ');
        }
        out.push_str(line);
        if line.is_empty() {
            out.push('\n');
        }
    }
    out
}

/// Words set in lines no wider than `width`.
fn wrap(s: &str, width: usize) -> Vec<String> {
    let mut lines = Vec::new();
    let s = reflow(s);
    for paragraph in s.lines() {
        let mut line = String::new();
        for word in paragraph.split_whitespace() {
            if !line.is_empty() && line.chars().count() + word.chars().count() + 1 > width {
                lines.push(std::mem::take(&mut line));
            }
            if !line.is_empty() {
                line.push(' ');
            }
            line.push_str(word);
        }
        lines.push(line);
    }
    lines
}

impl App {
    fn new(server: Server, root: PathBuf) -> Result<App, String> {
        let mut app = App {
            server,
            root,
            index: Vec::new(),
            by_name: HashMap::new(),
            history: vec![View::Home],
            pos: 0,
            decl: None,
            source: Vec::new(),
            show_outside: false,
            panels: Vec::new(),
            focus: (0, 0),
            size: (120, 40),
            header_hits: Vec::new(),
            status: String::new(),
            quit: false,
        };
        let index = app.server.ask(json!({"cmd": "index"}))?;
        app.index = index.as_array().map(|a| a.iter().map(item).collect()).unwrap_or_default();
        app.by_name =
            app.index.iter().enumerate().map(|(i, it)| (it.name.clone(), i)).collect();
        if let Some(note) = app.server.notes.lock().unwrap().last() {
            app.status = note.clone();
        }
        Ok(app)
    }

    fn project(&self) -> String {
        self.root.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default()
    }

    /// A file as it is written from the project's directory.
    fn relative(&self, file: &str) -> String {
        let root = self.root.to_string_lossy().to_string();
        let (root, parts): (Vec<&str>, Vec<&str>) = (root.split('/').collect(), file.split('/').collect());
        let shared = root.iter().zip(&parts).take_while(|(a, b)| a == b).count();
        // Beside the project, in a package it takes from a directory: written with `..`.
        if shared + 3 < root.len() || shared == 0 {
            return file.to_string();
        }
        let mut out = vec![".."; root.len() - shared];
        out.extend(&parts[shared..]);
        out.join("/")
    }

    fn place(&self, file: &str, line: u64) -> String {
        if file.is_empty() {
            String::new()
        } else {
            format!("{}:{line}", self.relative(file))
        }
    }

    fn view(&self) -> &View {
        &self.history[self.pos]
    }

    // -- Layout ---------------------------------------------------------------------------

    fn body(&self) -> Rect {
        Rect::new(0, 2, self.size.0, self.size.1.saturating_sub(3))
    }

    fn areas(&self) -> Vec<Rect> {
        let body = self.body();
        match self.view() {
            View::Home => {
                let [left, right] =
                    Layout::horizontal([Constraint::Percentage(50), Constraint::Fill(1)])
                        .areas(body);
                let [a, b, c] = Layout::vertical([Constraint::Fill(1); 3]).areas(right);
                vec![left, a, b, c]
            }
            View::Search { .. } => vec![body],
            View::Decl(_) => {
                let [left, right] =
                    Layout::horizontal([Constraint::Percentage(58), Constraint::Fill(1)])
                        .areas(body);
                let [top, bottom] =
                    Layout::vertical([Constraint::Fill(2), Constraint::Fill(1)]).areas(right);
                vec![left, top, bottom]
            }
        }
    }

    /// The width a statement is set in.
    fn statement_width(&self) -> usize {
        ((self.size.0 as usize * 58) / 100).saturating_sub(6).max(30)
    }

    // -- Moving between views -------------------------------------------------------------

    fn go(&mut self, view: View) {
        self.history.truncate(self.pos + 1);
        self.history.push(view);
        self.pos += 1;
        self.load();
    }

    fn back(&mut self) {
        if self.pos > 0 {
            self.pos -= 1;
            self.load();
        }
    }

    fn forward(&mut self) {
        if self.pos + 1 < self.history.len() {
            self.pos += 1;
            self.load();
        }
    }

    /// Fetches what the view shows and lays it out afresh.
    fn load(&mut self) {
        self.decl = None;
        self.source.clear();
        if let View::Decl(id) = self.view().clone() {
            let width = self.statement_width();
            match self.server.ask(json!({"cmd": "decl", "decl": id, "width": width})) {
                Ok(decl) => {
                    self.read_source(&decl);
                    self.note_focus(&decl);
                    self.decl = Some(decl);
                    self.status.clear();
                }
                Err(e) => self.status = e,
            }
        }
        self.rebuild();
        for panel in &mut self.panels {
            panel.scroll = 0;
        }
        let preferred = if matches!(self.view(), View::Decl(_)) { 1 } else { 0 };
        self.focus = (preferred, 0);
        self.focus_first(preferred);
    }

    fn read_source(&mut self, decl: &Value) {
        let (first, last) = (decl["line"].as_u64().unwrap_or(0), decl["endLine"].as_u64().unwrap_or(0));
        if let Ok(content) = std::fs::read_to_string(text(decl, "file")) {
            self.source = content
                .lines()
                .enumerate()
                .map(|(i, l)| (i as u64 + 1, l.to_string()))
                .filter(|(n, _)| *n >= first && *n <= last)
                .collect();
        }
    }

    /// Records the declaration on screen, for other tools to read.
    fn note_focus(&self, decl: &Value) {
        let dir = self.root.join(".lake").join("lean-atlas");
        if std::fs::create_dir_all(&dir).is_ok() {
            let focus = json!({
                "name": decl["name"], "kind": decl["kind"], "file": decl["file"],
                "line": decl["selectionLine"], "endLine": decl["endLine"],
            });
            let _ = std::fs::write(dir.join("focus.json"), format!("{focus:#}\n"));
        }
    }

    // -- Rows -----------------------------------------------------------------------------

    fn link(&self, it: &Item, prefix: Option<String>) -> Row {
        let mut spans = Vec::new();
        if let Some(prefix) = prefix {
            spans.push((prefix, dim()));
        }
        spans.push((tag(&it.kind).to_string(), kind_style(&it.kind)));
        spans.push((format!(" {}", it.name), Style::new()));
        let known = self.by_name.get(&it.name).map(|&i| &self.index[i]);
        if known.is_some_and(|k| k.sorry) {
            spans.push(("  sorry".into(), Style::new().fg(Color::Red).add_modifier(Modifier::BOLD)));
        }
        spans.push((format!("  {}", self.place(&it.file, it.line)), dim()));
        Row { spans, action: Some(Action::Open(it.id.clone())) }
    }

    fn header(title: impl Into<String>) -> Row {
        Row::styled(title, bold().fg(Color::Yellow))
    }

    fn rebuild(&mut self) {
        let scrolls: Vec<usize> = self.panels.iter().map(|p| p.scroll).collect();
        self.panels = match self.view().clone() {
            View::Home => self.home_panels(),
            View::Search { query, kind, file } => vec![self.search_panel(&query, kind, &file)],
            View::Decl(_) => self.decl_panels(),
        };
        for (panel, scroll) in self.panels.iter_mut().zip(scrolls) {
            panel.scroll = scroll.min(panel.rows.len().saturating_sub(1));
        }
    }

    fn home_panels(&self) -> Vec<Panel> {
        let theorems: Vec<&Item> = self.index.iter().filter(|i| i.kind == "theorem").collect();

        // The theorems nothing else uses, those with the most under them first.
        let mut top = Panel { title: "Top-level results".into(), ..Panel::default() };
        top.rows.push(Row::styled(
            "Theorems that nothing else in the project uses, those that build on the most first.",
            dim(),
        ));
        top.rows.push(Row::styled(
            "The number is the longest chain of the project's declarations under each.",
            dim(),
        ));
        top.rows.push(Row::blank());
        let mut roots: Vec<&Item> = theorems.iter().copied().filter(|i| i.users == 0).collect();
        roots.sort_by(|a, b| b.depth.cmp(&a.depth).then((&a.file, a.line).cmp(&(&b.file, b.line))));
        for it in roots {
            top.rows.push(self.link(it, Some(format!("{:>3} ", it.depth))));
        }

        let mut attention = Panel { title: "Needs attention".into(), ..Panel::default() };
        let sorries: Vec<&Item> = self.index.iter().filter(|i| i.sorry).collect();
        let axioms: Vec<&Item> = self.index.iter().filter(|i| i.kind == "axiom").collect();
        if sorries.is_empty() && axioms.is_empty() {
            attention.rows.push(Row::plain("Nothing: no sorry, and no axioms of the project's own."));
        }
        if !sorries.is_empty() {
            attention.rows.push(App::header(format!("Proofs with sorry ({})", sorries.len())));
            attention.rows.extend(sorries.iter().map(|it| self.link(it, None)));
            attention.rows.push(Row::blank());
        }
        if !axioms.is_empty() {
            attention.rows.push(App::header(format!("Axioms: taken without proof ({})", axioms.len())));
            attention.rows.extend(axioms.iter().map(|it| self.link(it, None)));
        }

        let mut used = Panel { title: "Most-used lemmas".into(), ..Panel::default() };
        let mut hubs: Vec<&Item> = self
            .index
            .iter()
            .filter(|i| i.users > 0 && matches!(i.kind.as_str(), "theorem" | "axiom"))
            .collect();
        hubs.sort_by(|a, b| b.users.cmp(&a.users).then(a.name.cmp(&b.name)));
        for it in hubs.into_iter().take(40) {
            used.rows.push(self.link(it, Some(format!("{:>3}× ", it.users))));
        }

        let mut files = Panel { title: "Files".into(), ..Panel::default() };
        let mut names: Vec<String> = self.index.iter().map(|i| i.file.clone()).collect();
        names.sort();
        names.dedup();
        for name in names {
            let here = self.index.iter().filter(|i| i.file == name);
            let thms = here.clone().filter(|i| i.kind == "theorem").count();
            let defs = here.clone().filter(|i| matches!(i.kind.as_str(), "def" | "instance" | "opaque")).count();
            let axms = here.clone().filter(|i| i.kind == "axiom").count();
            let mut counts = format!("  {thms} theorems, {defs} definitions");
            if axms > 0 {
                counts.push_str(&format!(", {axms} axioms"));
            }
            files.rows.push(Row {
                spans: vec![(self.relative(&name), Style::new()), (counts, dim())],
                action: Some(Action::SearchFile(name)),
            });
        }
        vec![top, attention, used, files]
    }

    fn matches(&self, query: &str, kind: usize, file: &Option<String>) -> Vec<&Item> {
        let words: Vec<String> = query.split_whitespace().map(str::to_lowercase).collect();
        self.index
            .iter()
            .filter(|i| file.as_ref().is_none_or(|f| &i.file == f))
            .filter(|i| match kind {
                1 => i.kind == "theorem",
                2 => matches!(i.kind.as_str(), "def" | "instance" | "opaque"),
                3 => i.kind == "axiom",
                4 => is_type(&i.kind),
                _ => true,
            })
            .filter(|i| {
                let name = i.name.to_lowercase();
                words.iter().all(|w| name.contains(w))
            })
            .collect()
    }

    fn search_panel(&self, query: &str, kind: usize, file: &Option<String>) -> Panel {
        let mut found = self.matches(query, kind, file);
        if file.is_some() {
            found.sort_by_key(|i| i.line);
        }
        let title = match file {
            Some(f) => format!("{} ({})", self.relative(f), found.len()),
            None => format!("Declarations ({})", found.len()),
        };
        let mut panel = Panel { title, ..Panel::default() };
        panel.rows.extend(found.into_iter().take(2000).map(|it| self.link(it, None)));
        if panel.rows.is_empty() {
            panel.rows.push(Row::styled("Nothing matches.", dim()));
        }
        panel
    }

    fn decl_panels(&self) -> Vec<Panel> {
        let Some(d) = &self.decl else {
            let mut panel = Panel { title: "Not found".into(), ..Panel::default() };
            panel.rows.push(Row::plain(self.status.clone()));
            return vec![panel, Panel::default(), Panel::default()];
        };
        let kind = text(d, "kind");
        let proposition = matches!(kind.as_str(), "theorem" | "axiom");

        // The statement.
        let mut left = Panel { title: "Statement".into(), ..Panel::default() };
        let rows = &mut left.rows;
        rows.push(Row {
            spans: vec![(format!("{kind} "), kind_style(&kind)), (text(d, "name"), bold().fg(Color::Cyan))],
            action: None,
        });
        let line = d["selectionLine"].as_u64().unwrap_or(0);
        rows.push(Row {
            spans: vec![
                (self.place(&text(d, "file"), line), dim()),
                ("   open in editor (o)".into(), Style::new().fg(Color::Cyan)),
            ],
            action: Some(Action::Editor),
        });
        let red = Style::new().fg(Color::Red).add_modifier(Modifier::BOLD);
        if d["sorryHere"].as_bool().unwrap_or(false) {
            rows.push(Row::styled("This proof contains sorry.", red));
        } else if d["sorry"].as_bool().unwrap_or(false) {
            rows.push(Row::styled("Something this proof uses contains sorry.", red));
        }
        let width = self.statement_width();
        if let Some(doc) = d["doc"].as_str() {
            rows.push(Row::blank());
            rows.extend(wrap(doc.trim(), width).into_iter().map(|l| Row::styled(l, dim())));
        }
        let push_block = |rows: &mut Vec<Row>, label: Option<String>, body: &str| {
            let mut first = true;
            for l in body.lines() {
                let mut spans = vec![("  ".to_string(), Style::new())];
                match (&label, first) {
                    (Some(label), true) => spans.push((format!("{label} : "), Style::new().fg(Color::Cyan))),
                    (Some(_), false) => spans.push(("    ".into(), Style::new())),
                    _ => {}
                }
                spans.push((l.to_string(), Style::new()));
                rows.push(Row { spans, action: None });
                first = false;
            }
        };
        let binders = list(d, "binders");
        let variables: Vec<&Value> = binders.iter().filter(|b| text(b, "kind") != "hypothesis").collect();
        let hypotheses: Vec<&Value> = binders.iter().filter(|b| text(b, "kind") == "hypothesis").collect();
        if !variables.is_empty() {
            rows.push(Row::blank());
            rows.push(App::header(if proposition { "For all" } else { "Arguments" }));
            // Neighbours of one type share a line.
            let mut groups: Vec<(Vec<String>, String)> = Vec::new();
            for v in variables {
                let name = if text(v, "kind") == "instance" { format!("[{}]", text(v, "name")) } else { text(v, "name") };
                match groups.last_mut() {
                    Some((names, ty)) if *ty == text(v, "type") => names.push(name),
                    _ => groups.push((vec![name], text(v, "type"))),
                }
            }
            for (names, ty) in groups {
                push_block(rows, Some(names.join(" ")), &ty);
            }
        }
        if !hypotheses.is_empty() {
            rows.push(Row::blank());
            rows.push(App::header(format!("Assuming ({})", hypotheses.len())));
            for h in hypotheses {
                let label = if h["anonymous"].as_bool().unwrap_or(false) { None } else { Some(text(h, "name")) };
                push_block(rows, label, &text(h, "type"));
            }
        }
        rows.push(Row::blank());
        rows.push(App::header(if proposition { "Then" } else { "Type" }));
        push_block(rows, None, &text(d, "conclusion"));
        if !self.source.is_empty() {
            rows.push(Row::blank());
            rows.push(App::header("Source"));
            for (n, l) in &self.source {
                rows.push(Row {
                    spans: vec![(format!("{n:>5} │ "), dim()), (l.clone(), Style::new())],
                    action: None,
                });
            }
        }

        // What it depends on.
        let mut deps = Panel { title: "Depends on".into(), ..Panel::default() };
        let project = |v: &&Value| text(v, "origin") == "project";
        let statement = list(d, "statementDeps");
        let proof = list(d, "proofDeps");
        // A constructor is not listed beside its type.
        let fold = |vs: Vec<&Value>| -> Vec<Item> {
            let names: Vec<String> = vs.iter().map(|v| text(v, "name")).collect();
            vs.into_iter()
                .filter(|v| {
                    let name = text(v, "name");
                    let parent = name.rsplit_once('.').map(|(p, _)| p.to_string());
                    !(matches!(text(v, "kind").as_str(), "constructor" | "recursor")
                        && parent.is_some_and(|p| names.contains(&p)))
                })
                .map(item)
                .collect()
        };
        let axioms = list(d, "axiomDeps");
        let own: Vec<Item> = axioms.iter().filter(project).map(item).collect();
        let lean: Vec<String> = axioms.iter().filter(|a| !project(a)).map(|a| text(a, "name")).collect();
        let group = |deps: &mut Panel, title: &str, items: Vec<Item>| {
            if !items.is_empty() {
                if !deps.rows.is_empty() {
                    deps.rows.push(Row::blank());
                }
                deps.rows.push(App::header(format!("{title} ({})", items.len())));
                deps.rows.extend(items.iter().map(|it| self.link(it, None)));
            }
        };
        group(&mut deps, "Rests on these axioms of the project", own);
        let theorems = proof.iter().filter(project).filter(|v| text(v, "kind") == "theorem").collect();
        group(&mut deps, "Proof uses: theorems", fold(theorems));
        let others = proof
            .iter()
            .filter(project)
            .filter(|v| !matches!(text(v, "kind").as_str(), "theorem" | "axiom"))
            .collect();
        group(&mut deps, "Proof uses: definitions and types", fold(others));
        group(&mut deps, "Statement mentions", fold(statement.iter().filter(project).collect()));
        let outside: Vec<&Value> =
            statement.iter().chain(proof.iter()).filter(|v| !project(v)).collect();
        if !deps.rows.is_empty() {
            deps.rows.push(Row::blank());
        }
        if !lean.is_empty() {
            deps.rows.push(Row::styled(format!("Lean's axioms: {}", lean.join(", ")), dim()));
        } else if axioms.is_empty() {
            deps.rows.push(Row::styled("No axioms.", dim()));
        }
        if !outside.is_empty() {
            let label = if self.show_outside { "▾ Hide" } else { "▸ Show" };
            deps.rows.push(Row {
                spans: vec![(
                    format!("{label} {} from outside the project (a)", outside.len()),
                    Style::new().fg(Color::Cyan),
                )],
                action: Some(Action::ToggleOutside),
            });
            if self.show_outside {
                let mut items = fold(outside);
                items.sort_by(|a, b| a.name.cmp(&b.name));
                deps.rows.extend(items.iter().map(|it| self.link(it, None)));
            }
        }

        let users: Vec<Item> = list(d, "usedBy").iter().map(item).collect();
        let mut used = Panel { title: format!("Used by ({})", users.len()), ..Panel::default() };
        if users.is_empty() {
            used.rows.push(Row::styled(
                if kind == "theorem" { "Nothing in the project uses this: a top-level result." } else { "Nothing in the project uses this." },
                dim(),
            ));
        }
        used.rows.extend(users.iter().map(|it| self.link(it, None)));
        vec![left, deps, used]
    }

    // -- Focus and scrolling --------------------------------------------------------------

    fn focus_first(&mut self, panel: usize) {
        if let Some(p) = self.panels.get(panel) {
            if let Some(row) = p.rows.iter().position(|r| r.action.is_some()) {
                self.focus = (panel, row);
            } else {
                self.focus = (panel, 0);
            }
        }
    }

    fn step(&mut self, down: bool) {
        let (p, row) = self.focus;
        let Some(panel) = self.panels.get_mut(p) else { return };
        let next = if down {
            (row + 1..panel.rows.len()).find(|&i| panel.rows[i].action.is_some())
        } else {
            (0..row.min(panel.rows.len())).rev().find(|&i| panel.rows[i].action.is_some())
        };
        match next {
            Some(i) => {
                self.focus.1 = i;
                let height = panel.inner.height.max(1) as usize;
                if i < panel.scroll {
                    panel.scroll = i.saturating_sub(1);
                } else if i >= panel.scroll + height {
                    panel.scroll = i + 1 - height;
                }
            }
            None => self.scroll(p, if down { 1 } else { -1 }),
        }
    }

    fn scroll(&mut self, panel: usize, by: isize) {
        if let Some(p) = self.panels.get_mut(panel) {
            let height = p.inner.height.max(1) as usize;
            let most = p.rows.len().saturating_sub(height);
            p.scroll = (p.scroll as isize + by).clamp(0, most as isize) as usize;
        }
    }

    fn next_panel(&mut self, forward: bool) {
        let n = self.panels.len();
        if n > 0 {
            let p = if forward { (self.focus.0 + 1) % n } else { (self.focus.0 + n - 1) % n };
            self.focus_first(p);
        }
    }

    /// The panel and the row drawn at a position.
    fn row_at(&self, x: u16, y: u16) -> Option<(usize, Option<usize>)> {
        for (i, p) in self.panels.iter().enumerate() {
            let outer = Rect::new(
                p.inner.x.saturating_sub(1),
                p.inner.y.saturating_sub(1),
                p.inner.width + 2,
                p.inner.height + 2,
            );
            if x >= outer.x && x < outer.x + outer.width && y >= outer.y && y < outer.y + outer.height {
                let inside = y >= p.inner.y && y < p.inner.y + p.inner.height;
                let row = p.scroll + (y.saturating_sub(p.inner.y)) as usize;
                return Some((i, (inside && row < p.rows.len()).then_some(row)));
            }
        }
        None
    }

    // -- Doing things ---------------------------------------------------------------------

    fn act(&mut self, action: Action) {
        match action {
            Action::Open(id) => self.go(View::Decl(id)),
            Action::Home => self.go(View::Home),
            Action::Back => self.back(),
            Action::Forward => self.forward(),
            Action::Search => self.go(View::Search { query: String::new(), kind: 0, file: None }),
            Action::SearchFile(file) => {
                self.go(View::Search { query: String::new(), kind: 0, file: Some(file) })
            }
            Action::Editor => self.open_editor(),
            Action::ToggleOutside => {
                self.show_outside = !self.show_outside;
                self.rebuild();
            }
            Action::Quit => self.quit = true,
        }
    }

    fn open_editor(&mut self) {
        let Some(d) = &self.decl else { return };
        let at = format!("{}:{}", text(d, "file"), d["selectionLine"].as_u64().unwrap_or(1));
        let editors: Vec<String> = match std::env::var("LEAN_ATLAS_EDITOR") {
            Ok(e) => vec![e],
            Err(_) => vec!["cursor".into(), "code".into()],
        };
        for editor in editors {
            let started = Command::new(&editor)
                .arg("-g")
                .arg(&at)
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn();
            if started.is_ok() {
                self.status = format!("opened in {editor}");
                return;
            }
        }
        self.status = "no editor found: set LEAN_ATLAS_EDITOR".into();
    }

    fn on_key(&mut self, key: KeyEvent) {
        if key.modifiers.contains(KeyModifiers::CONTROL) && key.code == KeyCode::Char('c') {
            self.quit = true;
            return;
        }
        let page = self.panels.get(self.focus.0).map(|p| p.inner.height as isize).unwrap_or(10);
        match key.code {
            KeyCode::Down => return self.step(true),
            KeyCode::Up => return self.step(false),
            KeyCode::PageDown => return self.scroll(self.focus.0, page),
            KeyCode::PageUp => return self.scroll(self.focus.0, -page),
            KeyCode::Enter => {
                let (p, row) = self.focus;
                if let Some(action) = self.panels.get(p).and_then(|p| p.rows.get(row)).and_then(|r| r.action.clone()) {
                    self.act(action);
                }
                return;
            }
            KeyCode::Esc => return self.back(),
            _ => {}
        }
        if let View::Search { query, kind, .. } = &mut self.history[self.pos] {
            // Typing goes to the search.
            match key.code {
                KeyCode::Char(c) => query.push(c),
                KeyCode::Backspace => {
                    if query.pop().is_none() {
                        return self.back();
                    }
                }
                KeyCode::Tab => *kind = (*kind + 1) % KINDS.len(),
                _ => return,
            }
            self.rebuild();
            self.panels[0].scroll = 0;
            self.focus_first(0);
            return;
        }
        match key.code {
            KeyCode::Char('q') => self.quit = true,
            KeyCode::Char('/') => self.act(Action::Search),
            KeyCode::Char('g') => self.act(Action::Home),
            KeyCode::Char('o') => self.act(Action::Editor),
            KeyCode::Char('a') => self.act(Action::ToggleOutside),
            KeyCode::Char('j') => self.step(true),
            KeyCode::Char('k') => self.step(false),
            KeyCode::Char(' ') => self.scroll(self.focus.0, page),
            KeyCode::Backspace | KeyCode::Left | KeyCode::Char('[') => self.back(),
            KeyCode::Right | KeyCode::Char(']') => self.forward(),
            KeyCode::Tab => self.next_panel(true),
            KeyCode::BackTab => self.next_panel(false),
            _ => {}
        }
    }

    fn on_mouse(&mut self, mouse: MouseEvent) {
        let (x, y) = (mouse.column, mouse.row);
        match mouse.kind {
            MouseEventKind::Moved => {
                if let Some((p, Some(row))) = self.row_at(x, y) {
                    if self.panels[p].rows[row].action.is_some() {
                        self.focus = (p, row);
                    }
                }
            }
            MouseEventKind::Down(MouseButton::Left) => {
                if y == 0 {
                    let hit = self.header_hits.iter().find(|(a, b, _)| x >= *a && x < *b).map(|h| h.2.clone());
                    if let Some(action) = hit {
                        self.act(action);
                    }
                } else if let Some((p, row)) = self.row_at(x, y) {
                    match row.and_then(|r| self.panels[p].rows[r].action.clone()) {
                        Some(action) => {
                            self.focus = (p, row.unwrap());
                            self.act(action);
                        }
                        None => self.focus_first(p),
                    }
                }
            }
            MouseEventKind::ScrollDown => {
                if let Some((p, _)) = self.row_at(x, y) {
                    self.scroll(p, 3);
                }
            }
            MouseEventKind::ScrollUp => {
                if let Some((p, _)) = self.row_at(x, y) {
                    self.scroll(p, -3);
                }
            }
            _ => {}
        }
    }

    fn on_event(&mut self, event: Event) {
        match event {
            Event::Key(key) if key.kind == KeyEventKind::Press => self.on_key(key),
            Event::Mouse(mouse) => self.on_mouse(mouse),
            Event::Resize(w, h) => {
                self.size = (w, h);
                // The statement is set to the width, so it is fetched again.
                let scrolls: Vec<usize> = self.panels.iter().map(|p| p.scroll).collect();
                let focus = self.focus;
                self.load();
                for (p, s) in self.panels.iter_mut().zip(scrolls) {
                    p.scroll = s.min(p.rows.len().saturating_sub(1));
                }
                self.focus = focus;
            }
            _ => {}
        }
    }

    // -- Drawing --------------------------------------------------------------------------

    fn draw(&mut self, frame: &mut Frame) {
        let area = frame.area();
        if (area.width, area.height) != self.size {
            self.size = (area.width, area.height);
        }

        // The first line: the name and the buttons.
        let button = Style::new().bg(Color::DarkGray).fg(Color::White);
        let buttons = [
            (" Home (g) ", Action::Home),
            (" ← Back ", Action::Back),
            (" Forward → ", Action::Forward),
            (" Search (/) ", Action::Search),
            (" Quit (q) ", Action::Quit),
        ];
        let mut spans = vec![Span::styled(" Lean Atlas ", bold().fg(Color::Cyan))];
        self.header_hits.clear();
        let mut x = spans[0].width() as u16;
        for (label, action) in buttons {
            spans.push(Span::raw(" "));
            x += 1;
            let span = Span::styled(label, button);
            let w = span.width() as u16;
            self.header_hits.push((x, x + w, action));
            x += w;
            spans.push(span);
        }
        frame.render_widget(Paragraph::new(Line::from(spans)), Rect::new(0, 0, area.width, 1));

        // The second: where we are.
        let context = match self.view() {
            View::Home => {
                let count = |f: &dyn Fn(&Item) -> bool| self.index.iter().filter(|i| f(i)).count();
                let mut files: Vec<&String> = self.index.iter().map(|i| &i.file).collect();
                files.sort();
                files.dedup();
                Line::from(vec![
                    Span::styled(format!(" {} ", self.project()), bold()),
                    Span::styled(
                        format!(
                            " {} files · {} theorems · {} definitions · {} axioms · {} with sorry",
                            files.len(),
                            count(&|i| i.kind == "theorem"),
                            count(&|i| matches!(i.kind.as_str(), "def" | "instance" | "opaque")),
                            count(&|i| i.kind == "axiom"),
                            count(&|i| i.sorry),
                        ),
                        dim(),
                    ),
                ])
            }
            View::Search { query, kind, .. } => Line::from(vec![
                Span::styled(" Search: ", bold()),
                Span::raw(query.clone()),
                Span::styled("█", Style::new().fg(Color::Cyan)),
                Span::styled(format!("    showing {} (Tab changes)", KINDS[*kind]), dim()),
            ]),
            View::Decl(_) => {
                // The way here.
                let mut trail: Vec<String> = Vec::new();
                for view in &self.history[..=self.pos] {
                    match view {
                        View::Home => trail = vec!["Home".into()],
                        View::Search { .. } => trail.push("Search".into()),
                        View::Decl(id) => {
                            let last = id.as_array().and_then(|a| a.last()).map(|v| match v {
                                Value::String(s) => s.clone(),
                                other => other.to_string(),
                            });
                            trail.push(last.unwrap_or_default());
                        }
                    }
                }
                let mut joined = trail.join(" › ");
                let room = (area.width as usize).saturating_sub(2);
                let length = joined.chars().count();
                if length > room {
                    joined = format!("…{}", joined.chars().skip(length - room + 1).collect::<String>());
                }
                Line::from(Span::styled(format!(" {joined}"), dim()))
            }
        };
        frame.render_widget(Paragraph::new(context), Rect::new(0, 1, area.width, 1));

        // The panels.
        let areas = self.areas();
        let focus = self.focus;
        for (i, (panel, rect)) in self.panels.iter_mut().zip(areas).enumerate() {
            let focused = focus.0 == i;
            let border = if focused { Style::new().fg(Color::Cyan) } else { dim() };
            let mut block = Block::bordered()
                .border_style(border)
                .title(Span::styled(format!(" {} ", panel.title), if focused { bold() } else { Style::new() }));
            panel.inner = block.inner(rect);
            let height = panel.inner.height as usize;
            panel.scroll = panel.scroll.min(panel.rows.len().saturating_sub(height.max(1)));
            let below = panel.rows.len().saturating_sub(panel.scroll + height);
            if below > 0 {
                block = block.title_bottom(Span::styled(format!(" ↓ {below} more "), dim()));
            }
            let lines: Vec<Line> = panel
                .rows
                .iter()
                .enumerate()
                .skip(panel.scroll)
                .take(height)
                .map(|(r, row)| {
                    let chosen = focused && focus.1 == r && row.action.is_some();
                    Line::from(
                        row.spans
                            .iter()
                            .map(|(s, style)| {
                                let style = if chosen { style.add_modifier(Modifier::REVERSED) } else { *style };
                                Span::styled(s.clone(), style)
                            })
                            .collect::<Vec<_>>(),
                    )
                })
                .collect();
            frame.render_widget(Paragraph::new(lines).block(block), rect);
        }

        // The last line: the keys, and what was last said.
        let keys = match self.view() {
            View::Search { .. } => " type to filter · ↑↓ choose · Enter open · Tab kind · Esc back",
            View::Decl(_) => " click or ↑↓ Enter: open · Tab: panel · ←/→: back/forward · o: editor · a: outside · /: search · q: quit",
            View::Home => " click or ↑↓ Enter: open · Tab: panel · /: search · q: quit",
        };
        let mut footer = vec![Span::styled(keys, dim())];
        if !self.status.is_empty() {
            footer.push(Span::styled(format!("   {}", self.status), Style::new().fg(Color::Yellow)));
        }
        frame.render_widget(
            Paragraph::new(Line::from(footer)),
            Rect::new(0, area.height.saturating_sub(1), area.width, 1),
        );
    }
}

// ---------------------------------------------------------------------------------------
// Starting

fn project_root() -> Result<PathBuf, String> {
    let mut dir = std::env::current_dir().map_err(|e| e.to_string())?;
    loop {
        if dir.join("lakefile.toml").exists() || dir.join("lakefile.lean").exists() {
            return dir.canonicalize().map_err(|e| e.to_string());
        }
        if !dir.pop() {
            return Err("no lakefile here or in any directory above".into());
        }
    }
}

/// Draws the app to text after some events, to check it without a terminal:
/// `--snapshot 120x40 key:down click:10,5 type:vault`.
fn snapshot(app: &mut App, size: &str, steps: &[String]) -> Result<(), String> {
    let (w, h) = size.split_once('x').ok_or("size is WIDTHxHEIGHT")?;
    let (w, h): (u16, u16) = (w.parse().map_err(|_| "width")?, h.parse().map_err(|_| "height")?);
    app.size = (w, h);
    app.load();
    let mut terminal = Terminal::new(TestBackend::new(w, h)).map_err(|e| e.to_string())?;
    terminal.draw(|f| app.draw(f)).map_err(|e| e.to_string())?;
    for step in steps {
        let events: Vec<Event> = match step.split_once(':') {
            Some(("click", at)) | Some(("move", at)) | Some(("wheel", at)) => {
                let (x, y) = at.split_once(',').ok_or("click:x,y")?;
                let kind = if step.starts_with("click") {
                    MouseEventKind::Down(MouseButton::Left)
                } else if step.starts_with("move") {
                    MouseEventKind::Moved
                } else {
                    MouseEventKind::ScrollDown
                };
                vec![Event::Mouse(MouseEvent {
                    kind,
                    column: x.parse().map_err(|_| "x")?,
                    row: y.parse().map_err(|_| "y")?,
                    modifiers: KeyModifiers::NONE,
                })]
            }
            Some(("type", s)) => s.chars().map(|c| Event::Key(KeyEvent::new(KeyCode::Char(c), KeyModifiers::NONE))).collect(),
            Some(("key", name)) => {
                let code = match name {
                    "down" => KeyCode::Down,
                    "up" => KeyCode::Up,
                    "enter" => KeyCode::Enter,
                    "tab" => KeyCode::Tab,
                    "esc" => KeyCode::Esc,
                    "backspace" => KeyCode::Backspace,
                    "left" => KeyCode::Left,
                    "right" => KeyCode::Right,
                    "pagedown" => KeyCode::PageDown,
                    other => KeyCode::Char(other.chars().next().ok_or("key")?),
                };
                vec![Event::Key(KeyEvent::new(code, KeyModifiers::NONE))]
            }
            _ => return Err(format!("unknown step '{step}'")),
        };
        for event in events {
            app.on_event(event);
        }
        terminal.draw(|f| app.draw(f)).map_err(|e| e.to_string())?;
    }
    let buffer = terminal.backend().buffer();
    for y in 0..h {
        let line: String = (0..w).map(|x| buffer[(x, y)].symbol()).collect();
        println!("{}", line.trim_end());
    }
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--help" || a == "-h") {
        println!("usage: lean-atlas [target]\n\nOpens the project the working directory is in. A target is File.lean:line,\na name, or the end of a name; without one, the overview opens.");
        return Ok(());
    }
    let root = project_root()?;
    let snap = args.iter().position(|a| a == "--snapshot");
    let target = match snap {
        Some(i) => args[..i].first().cloned(),
        None => args.first().cloned(),
    };
    if snap.is_none() {
        eprintln!("lean-atlas: loading {} ...", root.display());
    }
    let mut app = App::new(Server::start(&root)?, root)?;
    if let Some(target) = target {
        let found = app.server.ask(json!({"cmd": "show", "target": target, "width": 40}))?;
        app.history.push(View::Decl(found["id"].clone()));
        app.pos = 1;
    }
    if let Some(i) = snap {
        let size = args.get(i + 1).ok_or("--snapshot WIDTHxHEIGHT")?;
        return snapshot(&mut app, size, &args[i + 2..]);
    }

    let mut terminal = ratatui::init();
    let _ = execute!(std::io::stdout(), EnableMouseCapture);
    if let Ok(size) = terminal.size() {
        app.size = (size.width, size.height);
    }
    app.load();
    let result = loop {
        if let Err(e) = terminal.draw(|f| app.draw(f)) {
            break Err(e.to_string());
        }
        match event::read() {
            Ok(event) => app.on_event(event),
            Err(e) => break Err(e.to_string()),
        }
        if app.quit {
            break Ok(());
        }
    };
    let _ = execute!(std::io::stdout(), DisableMouseCapture);
    ratatui::restore();
    result
}

fn main() {
    if let Err(e) = run() {
        eprintln!("lean-atlas: {e}");
        std::process::exit(1);
    }
}
