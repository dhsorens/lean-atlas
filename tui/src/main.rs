//! Lean Atlas: the terminal app.
//!
//! It starts the Lean script (`lean/Atlas.lean`) in the project with `lake env lean --run`,
//! keeps it running, and asks it about the declarations the reader opens.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::mpsc::{self, Receiver, Sender};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;
use std::time::Duration;

use ratatui::backend::TestBackend;
use ratatui::crossterm::event::{
    self, DisableBracketedPaste, DisableMouseCapture, EnableBracketedPaste, EnableMouseCapture,
    Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers, MouseButton, MouseEvent, MouseEventKind,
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
    /// Starts the script in the project. Where modules cannot be loaded together, the side of
    /// each module in `keep` is kept.
    fn start(root: &Path, keep: &[String]) -> Result<Server, String> {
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
            .args(keep.iter().flat_map(|m| ["--keep", m.as_str()]))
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
    module: String,
    file: String,
    line: u64,
    users: u64,
    depth: u64,
    /// For a declaration nothing uses: how many of the project's declarations are under it.
    cone: u64,
    sorry: bool,
    /// For an axiom: the class it falls in, and the name it is judged under.
    class: String,
    rule: String,
    /// The tactic by which the proof rests on compiled code, if it does.
    compiled: String,
}

/// Whether a module is `scope` itself or sits in the folder of that name.
fn within(module: &str, scope: &str) -> bool {
    module.strip_prefix(scope).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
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
        module: text(v, "module"),
        file: text(v, "file"),
        line: v.get("selectionLine").and_then(Value::as_u64).unwrap_or(0),
        users: v.get("users").and_then(Value::as_u64).unwrap_or(0),
        depth: v.get("depth").and_then(Value::as_u64).unwrap_or(0),
        cone: v.get("cone").and_then(Value::as_u64).unwrap_or(0),
        sorry: v.get("sorryHere").and_then(Value::as_bool).unwrap_or(false),
        class: text(v, "axiomClass"),
        rule: text(v, "rule"),
        compiled: text(v, "compiled"),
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
// Axioms: which of them the reader accepts

/// In the order they are listed: what needs a look comes first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Verdict {
    Rejected,
    Unreviewed,
    Accepted,
}

impl Verdict {
    fn mark(self) -> &'static str {
        match self {
            Verdict::Rejected => "✗ ",
            Verdict::Unreviewed => "? ",
            Verdict::Accepted => "✓ ",
        }
    }

    fn words(self) -> &'static str {
        match self {
            Verdict::Rejected => "not accepted",
            Verdict::Unreviewed => "not reviewed",
            Verdict::Accepted => "accepted",
        }
    }

    fn style(self) -> Style {
        Style::new().fg(match self {
            Verdict::Rejected => Color::Red,
            Verdict::Unreviewed => Color::Yellow,
            Verdict::Accepted => Color::Green,
        })
    }
}

/// The reader's choices, kept in a file of their own so that they hold in every session.
/// Lean's axioms and the tactics are judged once for all projects; a project's own axioms
/// are filed under its directory.
struct Policy {
    path: PathBuf,
    project: String,
    choices: Value,
    /// Why the file could not be read; it is then left as it is.
    broken: Option<String>,
}

fn as_object(v: &mut Value) -> &mut serde_json::Map<String, Value> {
    if !v.is_object() {
        *v = json!({});
    }
    v.as_object_mut().unwrap()
}

impl Policy {
    fn load(root: &Path) -> Policy {
        let home = std::env::var("HOME").unwrap_or_else(|_| ".".into());
        let path = std::env::var("XDG_CONFIG_HOME")
            .map(PathBuf::from)
            .unwrap_or_else(|_| PathBuf::from(home).join(".config"))
            .join("lean-atlas")
            .join("axioms.json");
        let (choices, broken) = match std::fs::read_to_string(&path) {
            // Not there until the first choice is made.
            Err(_) => (json!({}), None),
            Ok(written) => match serde_json::from_str::<Value>(&written) {
                Ok(v) if v.is_object() => (v, None),
                Ok(_) => (json!({}), Some("it is not a JSON object".to_string())),
                Err(e) => (json!({}), Some(e.to_string())),
            },
        };
        Policy { path, project: root.to_string_lossy().to_string(), choices, broken }
    }

    /// What the reader chose, if they did.
    fn chosen(&self, rule: &str, class: &str) -> Option<bool> {
        let scope = if class == "project" {
            &self.choices["projects"][self.project.as_str()]
        } else {
            &self.choices
        };
        let has = |key: &str| list(scope, key).iter().any(|v| v.as_str() == Some(rule));
        if has("rejected") {
            Some(false)
        } else if has("accepted") {
            Some(true)
        } else {
            None
        }
    }

    /// Lean's three standard axioms are accepted, `sorry` and compiled code are not, and
    /// the rest wait for the reader.
    fn verdict(&self, rule: &str, class: &str) -> Verdict {
        match (self.chosen(rule, class), class) {
            (Some(true), _) => Verdict::Accepted,
            (Some(false), _) => Verdict::Rejected,
            (None, "standard") => Verdict::Accepted,
            (None, "sorry" | "compiled") => Verdict::Rejected,
            (None, _) => Verdict::Unreviewed,
        }
    }

    /// Records a choice, or with `None` takes it back, and writes the file.
    fn choose(&mut self, rule: &str, class: &str, choice: Option<bool>) -> Result<(), String> {
        if let Some(why) = &self.broken {
            return Err(format!("nothing saved: {} cannot be read ({why})", self.place()));
        }
        let mut scope = as_object(&mut self.choices);
        if class == "project" {
            scope = as_object(scope.entry("projects").or_insert_with(|| json!({})));
            scope = as_object(scope.entry(self.project.as_str()).or_insert_with(|| json!({})));
        }
        for (key, means) in [("accepted", true), ("rejected", false)] {
            let entry = scope.entry(key).or_insert_with(|| json!([]));
            if !entry.is_array() {
                *entry = json!([]);
            }
            let names = entry.as_array_mut().unwrap();
            names.retain(|v| v.as_str() != Some(rule));
            if choice == Some(means) {
                names.push(json!(rule));
            }
        }
        let wrote = self
            .path
            .parent()
            .map_or(Ok(()), std::fs::create_dir_all)
            .and_then(|_| std::fs::write(&self.path, format!("{:#}\n", self.choices)));
        wrote.map_err(|e| format!("nothing saved: {}: {e}", self.place()))
    }

    /// The file, as it is written from the home directory.
    fn place(&self) -> String {
        let path = self.path.to_string_lossy().to_string();
        match std::env::var("HOME") {
            Ok(home) if path.starts_with(&format!("{home}/")) => format!("~{}", &path[home.len()..]),
            _ => path,
        }
    }
}

/// Text cut to a width, with a mark where it was cut.
fn clip(s: &str, width: usize) -> String {
    if s.chars().count() <= width {
        return s.to_string();
    }
    let mut cut: String = s.chars().take(width.saturating_sub(1)).collect();
    cut.push('…');
    cut
}

/// An axiom in a line: what Lean's own say, and for another its note, or failing that its
/// statement.
fn gist(axiom: &Value) -> String {
    let squeeze = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    let statement = squeeze(&text(axiom, "statement"));
    let note = squeeze(text(axiom, "doc").split("\n\n").next().unwrap_or(""));
    if text(axiom, "axiomClass") == "compiled" && text(axiom, "rule") != text(axiom, "name") {
        format!("{} had compiled code decide: {statement}", text(axiom, "rule"))
    } else if !text(axiom, "about").is_empty() {
        text(axiom, "about")
    } else if !note.is_empty() {
        note
    } else {
        statement
    }
}

// ---------------------------------------------------------------------------------------
// The chat: questions to Claude about what is on screen

/// What Claude is told about where its answers go.
const CHAT_BRIEF: &str = "You are answering inside Lean Atlas, a terminal app for exploring the \
proofs of a Lean 4 project. The reader has an overview or one declaration on screen; each \
<on-screen> block describes it, and the latest one is what they see now. Your answer appears \
in a small pane of plain text about fifty columns wide: answer briefly and in plain prose, \
with no Markdown headings, tables or bold, and put Lean code on lines of its own. You may \
read the project's files. You cannot change files from here: if asked to, say what you would \
change.";

/// Where the chat sits.
#[derive(Clone, Copy, PartialEq)]
enum Side {
    Right,
    Left,
    Bottom,
}

#[derive(PartialEq)]
enum Voice {
    Reader,
    Claude,
    Note,
}

/// What comes back while Claude answers.
enum Heard {
    Session(String),
    Text(String),
    Doing(String),
    Failed(String),
    End,
}

/// An answer on its way.
struct Reply {
    child: Child,
    heard: Receiver<Heard>,
    errors: Option<JoinHandle<String>>,
}

impl Drop for Reply {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

struct Chat {
    open: bool,
    /// Whether the keys go to the chat.
    focused: bool,
    side: Side,
    said: Vec<(Voice, String)>,
    input: String,
    /// Lines scrolled up from the end.
    up: usize,
    /// Where it was last drawn.
    area: Rect,
    hits: Vec<(u16, u16, Action)>,
    /// The conversation, as Claude names it, to carry on with.
    session: Option<String>,
    reply: Option<Reply>,
    doing: String,
    /// The screen as Claude was last told of it.
    told: String,
}

impl Chat {
    fn new() -> Chat {
        Chat {
            open: false,
            focused: false,
            side: Side::Right,
            said: Vec::new(),
            input: String::new(),
            up: 0,
            area: Rect::default(),
            hits: Vec::new(),
            session: None,
            reply: None,
            doing: String::new(),
            told: String::new(),
        }
    }

    fn contains(&self, x: u16, y: u16) -> bool {
        let a = self.area;
        self.open && x >= a.x && x < a.x + a.width && y >= a.y && y < a.y + a.height
    }
}

/// Reads Claude's stream of events, one JSON object per line, and passes on what matters.
fn listen(out: ChildStdout, to: Sender<Heard>) {
    let mut spoke = false;
    for line in BufReader::new(out).lines().map_while(Result::ok) {
        let Ok(v) = serde_json::from_str::<Value>(&line) else { continue };
        match v["type"].as_str() {
            Some("system") if v["subtype"] == "init" => {
                let _ = to.send(Heard::Session(text(&v, "session_id")));
            }
            Some("stream_event") => {
                let e = &v["event"];
                match e["type"].as_str() {
                    Some("content_block_delta") if e["delta"]["type"] == "text_delta" => {
                        spoke = true;
                        let _ = to.send(Heard::Text(text(&e["delta"], "text")));
                    }
                    // What is said after looking something up starts a paragraph.
                    Some("content_block_start") if spoke && e["content_block"]["type"] == "text" => {
                        let _ = to.send(Heard::Text("\n\n".into()));
                    }
                    _ => {}
                }
            }
            Some("assistant") => {
                for block in list(&v["message"], "content") {
                    if block["type"] != "tool_use" {
                        continue;
                    }
                    let input = &block["input"];
                    let doing = match block["name"].as_str() {
                        Some("Read") => {
                            let file = text(input, "file_path");
                            format!("reading {}", file.rsplit('/').next().unwrap_or(&file))
                        }
                        Some("Grep") => format!("searching for {}", text(input, "pattern")),
                        Some("Glob") => format!("looking for {}", text(input, "pattern")),
                        other => other.unwrap_or("working").to_string(),
                    };
                    let _ = to.send(Heard::Doing(doing));
                }
            }
            Some("result") => {
                if v["is_error"].as_bool().unwrap_or(false) {
                    let _ = to.send(Heard::Failed(text(&v, "result")));
                } else if !spoke {
                    let _ = to.send(Heard::Text(text(&v, "result")));
                }
            }
            _ => {}
        }
    }
    let _ = to.send(Heard::End);
}

/// A paragraph of a docstring as pieces of text in their styles: `code`, **strong** and
/// *emphasis* are shown as such, without the marks.
fn inline_markdown(s: &str) -> Vec<(String, Style)> {
    let (mut code, mut strong, mut emphasis) = (false, false, false);
    let style = |code: bool, strong: bool, emphasis: bool| {
        let mut style = if code { Style::new().fg(Color::Cyan) } else { Style::new() };
        if strong {
            style = style.add_modifier(Modifier::BOLD);
        }
        if emphasis {
            style = style.add_modifier(Modifier::ITALIC);
        }
        style
    };
    let mut pieces: Vec<(String, Style)> = Vec::new();
    let mut piece = String::new();
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        let next = chars.peek().copied();
        // A star with a space after it, outside emphasis, is a star: `a * b` outside code.
        let mark = match c {
            '`' => true,
            '*' if !code && next == Some('*') => true,
            '*' if !code => emphasis || next.is_some_and(|n| !n.is_whitespace()),
            _ => false,
        };
        if !mark {
            piece.push(c);
            continue;
        }
        if !piece.is_empty() {
            pieces.push((std::mem::take(&mut piece), style(code, strong, emphasis)));
        }
        match c {
            '`' => code = !code,
            _ if next == Some('*') => {
                chars.next();
                strong = !strong;
            }
            _ => emphasis = !emphasis,
        }
    }
    if !piece.is_empty() {
        pieces.push((piece, style(code, strong, emphasis)));
    }
    pieces
}

/// Styled text set in lines no wider than `width`, the first after `first` and the rest after
/// as many spaces. Text not parted by a space stays together, as `` `f`, `` does.
fn wrap_styled(pieces: &[(String, Style)], width: usize, first: &str) -> Vec<Row> {
    // Words, each made of the pieces of text in it.
    let mut words: Vec<Vec<(String, Style)>> = Vec::new();
    let mut open = false;
    for (text, style) in pieces {
        for (i, part) in text.split(' ').enumerate() {
            if i > 0 {
                open = false;
            }
            if part.is_empty() {
                continue;
            }
            match words.last_mut() {
                Some(word) if open => word.push((part.to_string(), *style)),
                _ => words.push(vec![(part.to_string(), *style)]),
            }
            open = true;
        }
    }
    let indent = " ".repeat(first.chars().count());
    let mut rows = Vec::new();
    let mut line: Vec<(String, Style)> = vec![(first.to_string(), Style::new())];
    let mut used = indent.len();
    let mut empty = true;
    for word in words {
        let length: usize = word.iter().map(|(t, _)| t.chars().count()).sum();
        if !empty && used + 1 + length > width {
            rows.push(Row { spans: std::mem::replace(&mut line, vec![(indent.clone(), Style::new())]), action: None });
            used = indent.len();
            empty = true;
        }
        if !empty {
            line.push((" ".into(), Style::new()));
            used += 1;
        }
        used += length;
        line.extend(word);
        empty = false;
    }
    if !empty {
        rows.push(Row { spans: line, action: None });
    }
    rows
}

/// A docstring as rows to read: paragraphs set to the width, list items with a bullet,
/// headings in bold, and code blocks as written.
fn doc_rows(doc: &str, width: usize) -> Vec<Row> {
    let width = width.max(20);
    let mut rows: Vec<Row> = Vec::new();
    // The paragraph or list item being read, and the bullet it is set after.
    let mut block: Vec<&str> = Vec::new();
    let mut bullet = String::new();
    let end_block = |rows: &mut Vec<Row>, block: &mut Vec<&str>, bullet: &mut String| {
        if !block.is_empty() {
            rows.extend(wrap_styled(&inline_markdown(&block.join(" ")), width, bullet));
            block.clear();
            bullet.clear();
        }
    };
    let mut fenced = false;
    for line in doc.trim().lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("```") {
            end_block(&mut rows, &mut block, &mut bullet);
            fenced = !fenced;
            continue;
        }
        if fenced {
            let shown: String = line.chars().take(width.saturating_sub(2)).collect();
            rows.push(Row::styled(format!("  {shown}"), Style::new().fg(Color::Cyan)));
            continue;
        }
        if trimmed.is_empty() {
            end_block(&mut rows, &mut block, &mut bullet);
            if rows.last().is_some_and(|r| !r.spans.is_empty()) {
                rows.push(Row::blank());
            }
            continue;
        }
        if let Some(heading) = trimmed.strip_prefix('#') {
            end_block(&mut rows, &mut block, &mut bullet);
            let pieces: Vec<(String, Style)> = inline_markdown(heading.trim_start_matches('#').trim())
                .into_iter()
                .map(|(t, s)| (t, s.add_modifier(Modifier::BOLD)))
                .collect();
            rows.extend(wrap_styled(&pieces, width, ""));
            continue;
        }
        // A list item: `- `, `* `, `+ `, or a number and a dot.
        let numbered = trimmed
            .split_once(". ")
            .filter(|(n, _)| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()))
            .map(|(n, rest)| (format!("{n}. "), rest));
        let item = match trimmed.split_at_checked(2) {
            Some(("- " | "* " | "+ ", rest)) => Some(("• ".to_string(), rest)),
            _ => numbered,
        };
        if let Some((mark, rest)) = item {
            end_block(&mut rows, &mut block, &mut bullet);
            let depth = line.len() - line.trim_start().len();
            bullet = format!("{}{mark}", " ".repeat(depth.min(8)));
            block.push(rest);
            continue;
        }
        block.push(trimmed);
    }
    end_block(&mut rows, &mut block, &mut bullet);
    while rows.last().is_some_and(|r| r.spans.is_empty()) {
        rows.pop();
    }
    rows
}

/// Text set in lines no wider than `width`, keeping its own line breaks and indentation.
fn wrap_as_written(s: &str, width: usize) -> Vec<String> {
    let width = width.max(8);
    let mut lines = Vec::new();
    for written in s.lines() {
        let indent: String = written.chars().take_while(|c| *c == ' ').take(width / 2).collect();
        let mut line = indent.clone();
        let mut empty = true;
        for word in written.split_whitespace() {
            let mut word: Vec<char> = word.chars().collect();
            loop {
                let used = line.chars().count();
                if used + word.len() + usize::from(!empty) <= width {
                    if !empty {
                        line.push(' ');
                    }
                    line.extend(word);
                    empty = false;
                    break;
                }
                if empty {
                    // Too long for a line of its own: broken where the line ends.
                    line.extend(word.drain(..width - used));
                }
                lines.push(std::mem::replace(&mut line, indent.clone()));
                empty = true;
            }
        }
        lines.push(line);
    }
    lines
}

// ---------------------------------------------------------------------------------------
// The screen: panels of rows, some of which do something when chosen

#[derive(Clone, Debug, PartialEq, Eq)]
enum Action {
    Open(Value),
    Home,
    Back,
    Forward,
    Search,
    SearchFile(String),
    Editor,
    ToggleOutside,
    ToggleModule(String),
    ToggleAllModules,
    ToggleTopGrouping,
    /// Load the project again with the other side of a clash kept.
    SwitchSide,
    /// Show on the overview only what is in this module, or the folder of modules.
    Scope(String),
    /// Accept or reject an axiom, or with `None` go back to the default.
    Judge(Option<bool>),
    ChatToggle,
    ChatMove,
    /// Empty the chat and start a new conversation.
    ChatClear,
    Quit,
}

/// Modules that could not be loaded together: the one kept, and the others, which the modules
/// that use them were left out with.
struct Clash {
    kept: String,
    others: Vec<String>,
}

#[derive(Clone)]
enum View {
    Home,
    Search { query: String, kind: usize, file: Option<String> },
    Decl(Value),
}

const KINDS: [&str; 6] = ["everything", "theorems", "definitions", "axioms", "types", "modules"];
/// The kind under which the search lists modules and the folders they sit in.
const MODULES: usize = 5;

/// A module, or a folder of them, with what it holds.
struct Place {
    name: String,
    modules: usize,
    top: usize,
    sorries: usize,
}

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
    top_by_module: bool,
    top_expanded: HashSet<String>,
    /// The modules whose side is kept where modules cannot be loaded together.
    keep: Vec<String>,
    clashes: Vec<Clash>,
    /// The `keep` to load the project again with, once the screen says so.
    reload: Option<Vec<String>>,
    /// The module, or folder of modules, the overview is narrowed to.
    scope: Option<String>,
    panels: Vec<Panel>,
    /// The panel and the row the keys act on.
    focus: (usize, usize),
    size: (u16, u16),
    header_hits: Vec<(u16, u16, Action)>,
    chat: Chat,
    policy: Policy,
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
    fn new(server: Server, root: PathBuf, keep: Vec<String>) -> Result<App, String> {
        let mut app = App {
            server,
            policy: Policy::load(&root),
            root,
            index: Vec::new(),
            by_name: HashMap::new(),
            history: vec![View::Home],
            pos: 0,
            decl: None,
            source: Vec::new(),
            show_outside: false,
            top_by_module: false,
            top_expanded: HashSet::new(),
            keep: Vec::new(),
            clashes: Vec::new(),
            reload: None,
            scope: None,
            panels: Vec::new(),
            focus: (0, 0),
            size: (120, 40),
            header_hits: Vec::new(),
            chat: Chat::new(),
            status: String::new(),
            quit: false,
        };
        app.keep = keep;
        app.read_project()?;
        Ok(app)
    }

    /// Asks the script for the project's declarations and what it could not load together.
    fn read_project(&mut self) -> Result<(), String> {
        let index = self.server.ask(json!({"cmd": "index"}))?;
        self.index = index.as_array().map(|a| a.iter().map(item).collect()).unwrap_or_default();
        self.by_name =
            self.index.iter().enumerate().map(|(i, it)| (it.name.clone(), i)).collect();
        let clashes = self.server.ask(json!({"cmd": "clashes"}))?;
        let names = |v: &Value| -> Vec<String> {
            v.as_array().map(|a| a.iter().filter_map(|m| m.as_str().map(String::from)).collect()).unwrap_or_default()
        };
        self.clashes = clashes
            .as_array()
            .map(|a| a.iter().map(|c| Clash { kept: text(c, "kept"), others: names(&c["others"]) }).collect())
            .unwrap_or_default();
        if let Some(note) = self.server.notes.lock().unwrap().last() {
            self.status = note.clone();
        }
        Ok(())
    }

    /// Asks for the project to be loaded again with the next side of the first clash kept.
    fn switch_side(&mut self) {
        let Some(clash) = self.clashes.first() else {
            self.status = "every module is loaded: there is no other side".into();
            return;
        };
        let sides: Vec<&String> = std::iter::once(&clash.kept).chain(&clash.others).collect();
        let next = sides[1 % sides.len()].clone();
        let mut keep: Vec<String> = self.keep.iter().filter(|m| !sides.contains(m)).cloned().collect();
        keep.push(next.clone());
        self.status = format!("loading the project again with {next} kept ...");
        self.reload = Some(keep);
    }

    /// Loads the project again. The script running now stops first: two at once would hold
    /// the project twice in memory.
    fn restart(&mut self, keep: Vec<String>) -> Result<(), String> {
        let _ = self.server.child.kill();
        let _ = self.server.child.wait();
        self.server = Server::start(&self.root, &keep)?;
        self.keep = keep;
        self.read_project()?;
        self.history = vec![View::Home];
        self.pos = 0;
        self.scope = None;
        self.top_expanded.clear();
        self.load();
        self.focus_top(0);
        Ok(())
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

    /// Where the panels go, and the chat when it is open.
    fn layout(&self) -> (Vec<Rect>, Option<Rect>) {
        let mut body = self.body();
        let side = self.chat.open.then_some(self.chat.side);
        let height = |within: Rect| Constraint::Length((within.height * 2 / 5).max(8));
        let mut chat = None;
        if side == Some(Side::Bottom) {
            let [top, bottom] = Layout::vertical([Constraint::Fill(1), height(body)]).areas(body);
            body = top;
            chat = Some(bottom);
        }
        let share = if matches!(self.view(), View::Home) { 50 } else { 58 };
        let [mut left, mut right] =
            Layout::horizontal([Constraint::Percentage(share), Constraint::Fill(1)]).areas(body);
        let search = matches!(self.view(), View::Search { .. });
        if matches!(side, Some(Side::Right | Side::Left)) {
            let column = if side == Some(Side::Right) { &mut right } else { &mut left };
            if search {
                // One list: it keeps the other column, and the chat has this one.
                chat = Some(*column);
            } else {
                let [top, bottom] =
                    Layout::vertical([Constraint::Fill(1), height(*column)]).areas(*column);
                *column = top;
                chat = Some(bottom);
            }
        }
        let panels = match self.view() {
            View::Home => {
                let [a, b, c] = Layout::vertical([Constraint::Fill(1); 3]).areas(right);
                vec![left, a, b, c]
            }
            View::Search { .. } => match side {
                Some(Side::Right) => vec![left],
                Some(Side::Left) => vec![right],
                _ => vec![body],
            },
            View::Decl(_) => {
                let [top, bottom] =
                    Layout::vertical([Constraint::Fill(2), Constraint::Fill(1)]).areas(right);
                vec![left, top, bottom]
            }
        };
        (panels, chat)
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
        if it.kind == "axiom" {
            let verdict = self.policy.verdict(&it.rule, &it.class);
            spans.push((verdict.mark().into(), verdict.style()));
            spans.push((tag(&it.kind).to_string(), verdict.style()));
        } else {
            spans.push((tag(&it.kind).to_string(), kind_style(&it.kind)));
        }
        spans.push((format!(" {}", it.name), Style::new()));
        let known = self.by_name.get(&it.name).map(|&i| &self.index[i]);
        if known.is_some_and(|k| k.sorry) {
            spans.push(("  sorry".into(), Style::new().fg(Color::Red).add_modifier(Modifier::BOLD)));
        }
        if let Some(by) = known.map(|k| &k.compiled).filter(|by| !by.is_empty()) {
            let verdict = self.policy.verdict(by, "compiled");
            spans.push((format!("  {by}"), verdict.style().add_modifier(Modifier::BOLD)));
        }
        spans.push((format!("  {}", self.place(&it.file, it.line)), dim()));
        Row { spans, action: Some(Action::Open(it.id.clone())) }
    }

    fn header(title: impl Into<String>) -> Row {
        Row::styled(title, bold().fg(Color::Yellow))
    }

    fn module_name(&self, it: &Item) -> String {
        if it.module.is_empty() {
            self.relative(&it.file)
        } else {
            it.module.clone()
        }
    }

    /// Whether a declaration is in the module, or folder of modules, the overview shows.
    fn in_scope(&self, it: &Item) -> bool {
        self.scope.as_ref().is_none_or(|s| within(&self.module_name(it), s))
    }

    /// Every module and every folder above one, in order, so that each folder comes just
    /// before what is in it.
    fn places(&self) -> Vec<Place> {
        let mut found: BTreeMap<String, Place> = BTreeMap::new();
        let mut modules: BTreeMap<String, (usize, usize)> = BTreeMap::new();
        for it in &self.index {
            let counts = modules.entry(self.module_name(it)).or_default();
            counts.0 += usize::from(it.kind == "theorem" && it.users == 0);
            counts.1 += usize::from(it.sorry);
        }
        for (module, (top, sorries)) in modules {
            let parts: Vec<&str> = module.split('.').collect();
            for n in 1..=parts.len() {
                let name = parts[..n].join(".");
                let place = found.entry(name.clone()).or_insert(Place { name, modules: 0, top: 0, sorries: 0 });
                place.modules += 1;
                place.top += top;
                place.sorries += sorries;
            }
        }
        // `A.B` and `A.B.C` sort apart when a name such as `A.B-x` falls between them.
        let mut places: Vec<Place> = found.into_values().collect();
        places.sort_by(|a, b| a.name.split('.').cmp(b.name.split('.')));
        places
    }

    /// The modules and folders whose names hold every word typed.
    fn place_matches(&self, query: &str) -> Vec<Place> {
        let words: Vec<String> = query.split_whitespace().map(str::to_lowercase).collect();
        self.places()
            .into_iter()
            .filter(|p| {
                let name = p.name.to_lowercase();
                words.iter().all(|w| name.contains(w))
            })
            .collect()
    }

    /// The theorems nothing else in the project uses, those that rest on the most first.
    fn top_level(&self) -> Vec<&Item> {
        let mut roots: Vec<&Item> = self
            .index
            .iter()
            .filter(|i| i.kind == "theorem" && i.users == 0 && self.in_scope(i))
            .collect();
        roots.sort_by(|a, b| {
            b.cone
                .cmp(&a.cone)
                .then(b.depth.cmp(&a.depth))
                .then((&a.file, a.line).cmp(&(&b.file, b.line)))
        });
        roots
    }

    fn rebuild(&mut self) {
        let prev: Vec<(usize, Rect)> = self.panels.iter().map(|p| (p.scroll, p.inner)).collect();
        self.panels = match self.view().clone() {
            View::Home => self.home_panels(),
            View::Search { query, kind, file } => vec![self.search_panel(&query, kind, &file)],
            View::Decl(_) => self.decl_panels(),
        };
        if self.panels.len() == prev.len() {
            for (panel, (scroll, inner)) in self.panels.iter_mut().zip(prev) {
                panel.inner = inner;
                panel.scroll = scroll.min(panel.rows.len().saturating_sub(1));
            }
        }
    }

    fn home_panels(&self) -> Vec<Panel> {
        // The theorems nothing else uses, those that rest on the most first.
        let mut top = Panel {
            title: if self.top_by_module {
                "Top-level results (by module)".into()
            } else {
                "Top-level results".into()
            },
            ..Panel::default()
        };
        let hint = if self.top_by_module {
            "Theorems nothing uses, by module (m: flat, z: fold)."
        } else {
            "Theorems nothing uses, largest first (m: by module)."
        };
        if let Some(scope) = &self.scope {
            top.title.push_str(&format!(" in {scope}"));
        }
        top.rows.push(Row::styled(hint, dim()));
        top.rows.push(Row::styled("Numbers: declarations under each · longest chain.", dim()));
        top.rows.push(Row::blank());
        let roots = self.top_level();
        if self.top_by_module {
            let mut by_mod: BTreeMap<String, Vec<&Item>> = BTreeMap::new();
            for it in roots {
                by_mod.entry(self.module_name(it)).or_default().push(it);
            }
            let mut groups: Vec<(String, Vec<&Item>)> = by_mod.into_iter().collect();
            // Each module's theorems keep the ranking, so its first is its top one.
            groups.sort_by(|a, b| {
                let ca = a.1.first().map_or(0, |i| i.cone);
                let cb = b.1.first().map_or(0, |i| i.cone);
                cb.cmp(&ca).then(a.0.cmp(&b.0))
            });
            for (module, items) in groups {
                let expanded = self.top_expanded.contains(&module);
                let chevron = if expanded { "▾ " } else { "▸ " };
                let count = items.len();
                let plural = if count == 1 { "" } else { "s" };
                // The last part of its name: the rest often repeats the module.
                let best = items.first().map_or("", |i| i.name.rsplit('.').next().unwrap_or(&i.name));
                top.rows.push(Row {
                    spans: vec![
                        (chevron.into(), Style::new().fg(Color::Cyan)),
                        (module.clone(), bold()),
                        (format!("  {count} theorem{plural} · top: {best}"), dim()),
                    ],
                    action: Some(Action::ToggleModule(module)),
                });
                if expanded {
                    for it in items {
                        top.rows.push(self.link(it, Some(format!("  {:>5} {:>3} ", it.cone, it.depth))));
                    }
                }
            }
        } else {
            for it in roots {
                top.rows.push(self.link(it, Some(format!("{:>5} {:>3} ", it.cone, it.depth))));
            }
        }

        let mut attention = Panel { title: "Needs attention".into(), ..Panel::default() };
        // Only the first clash switches: the others are listed so that what is missing is said.
        for (i, clash) in self.clashes.iter().enumerate() {
            let mut spans = vec![
                ("Not loaded: ".into(), Style::new().fg(Color::Yellow).add_modifier(Modifier::BOLD)),
                (format!("what uses {}", clash.others.join(", ")), Style::new()),
            ];
            if i == 0 {
                spans.push(("  x: switch".into(), Style::new().fg(Color::Cyan)));
            }
            attention.rows.push(Row { spans, action: (i == 0).then_some(Action::SwitchSide) });
        }
        if !self.clashes.is_empty() {
            attention.rows.push(Row::blank());
        }
        let sorries: Vec<&Item> = self.index.iter().filter(|i| i.sorry && self.in_scope(i)).collect();
        let compiled: Vec<&Item> = self
            .index
            .iter()
            .filter(|i| !i.compiled.is_empty() && self.in_scope(i))
            .filter(|i| self.policy.verdict(&i.compiled, "compiled") != Verdict::Accepted)
            .collect();
        let mut axioms: Vec<&Item> =
            self.index.iter().filter(|i| i.kind == "axiom" && self.in_scope(i)).collect();
        axioms.sort_by_key(|i| self.policy.verdict(&i.rule, &i.class));
        if sorries.is_empty() && compiled.is_empty() && axioms.is_empty() {
            attention.rows.push(Row::plain(
                "Nothing: no sorry, no proof by compiled code, and no axioms of the project's own.",
            ));
        }
        if !sorries.is_empty() {
            attention.rows.push(App::header(format!("Proofs with sorry ({})", sorries.len())));
            attention.rows.extend(sorries.iter().map(|it| self.link(it, None)));
            attention.rows.push(Row::blank());
        }
        if !compiled.is_empty() {
            attention.rows.push(App::header(format!(
                "Proofs the kernel did not check: by compiled code ({})",
                compiled.len()
            )));
            attention.rows.extend(compiled.iter().map(|it| self.link(it, None)));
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
            .filter(|i| i.users > 0 && matches!(i.kind.as_str(), "theorem" | "axiom") && self.in_scope(i))
            .collect();
        hubs.sort_by(|a, b| b.users.cmp(&a.users).then(a.name.cmp(&b.name)));
        for it in hubs.into_iter().take(40) {
            used.rows.push(self.link(it, Some(format!("{:>3}× ", it.users))));
        }

        let mut files = Panel { title: "Files".into(), ..Panel::default() };
        let mut names: Vec<String> =
            self.index.iter().filter(|i| self.in_scope(i)).map(|i| i.file.clone()).collect();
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
                let path = self.module_path(i).to_lowercase();
                words.iter().all(|w| name.contains(w) || path.contains(w))
            })
            .collect()
    }

    /// A declaration's name written after its module, as in `A.B.thm` for `thm` in module
    /// `A.B`. Where the name begins with the end of the module, that part is written once:
    /// `B.thm` in module `A.B` is `A.B.thm`, as is `A.B.thm` itself.
    fn module_path(&self, it: &Item) -> String {
        let module: Vec<&str> = it.module.split('.').filter(|p| !p.is_empty()).collect();
        let name: Vec<&str> = it.name.split('.').collect();
        let shared = (0..=module.len().min(name.len()))
            .rev()
            .find(|&k| module[module.len() - k..] == name[..k])
            .unwrap_or(0);
        module.iter().chain(&name[shared..]).copied().collect::<Vec<_>>().join(".")
    }

    fn search_panel(&self, query: &str, kind: usize, file: &Option<String>) -> Panel {
        if kind == MODULES {
            return self.places_panel(query);
        }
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

    /// Modules and folders of them. With nothing typed, all of them as a tree; with words
    /// typed, those whose names hold them, written out in full.
    fn places_panel(&self, query: &str) -> Panel {
        let found = self.place_matches(query);
        let tree = query.trim().is_empty();
        let mut panel = Panel { title: format!("Modules ({})", found.len()), ..Panel::default() };
        panel.rows.push(Row::styled("Enter: show only this on the overview.", dim()));
        panel.rows.push(Row::blank());
        for place in found {
            let depth = place.name.matches('.').count();
            let shown = if tree {
                let last = place.name.rsplit('.').next().unwrap_or(&place.name);
                format!("{}{last}", "  ".repeat(depth))
            } else {
                place.name.clone()
            };
            let mut about = Vec::new();
            if place.modules > 1 {
                about.push(format!("{} modules", place.modules));
            }
            if place.top > 0 {
                about.push(format!("{} top-level", place.top));
            }
            if place.sorries > 0 {
                about.push(format!("{} with sorry", place.sorries));
            }
            let style = if place.modules > 1 { bold() } else { Style::new() };
            panel.rows.push(Row {
                spans: vec![(shown, style), (format!("  {}", about.join(" · ")), dim())],
                action: Some(Action::Scope(place.name)),
            });
        }
        if panel.rows.len() == 2 {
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
        if kind == "axiom" {
            let (rule, class) = (text(d, "rule"), text(d, "axiomClass"));
            let verdict = self.policy.verdict(&rule, &class);
            let chosen = self.policy.chosen(&rule, &class).is_some();
            let mut words = verdict.words().to_string();
            words[..1].make_ascii_uppercase();
            rows.push(Row::blank());
            rows.push(Row {
                spans: vec![
                    (format!("{}{words}", verdict.mark()), verdict.style().add_modifier(Modifier::BOLD)),
                    (if chosen { "  your choice" } else { "  by default" }.into(), dim()),
                ],
                action: None,
            });
            if rule != text(d, "name") {
                let scope = format!("Judged together with everything else {rule} states.");
                rows.extend(wrap(&scope, width).into_iter().map(|l| Row::styled(l, dim())));
            }
            let choices = [
                (verdict != Verdict::Accepted, "  accept (y)", Some(true)),
                (verdict != Verdict::Rejected, "  reject (n)", Some(false)),
                (chosen, "  back to the default (u)", None),
            ];
            for (_, label, choice) in choices.into_iter().filter(|c| c.0) {
                rows.push(Row {
                    spans: vec![(label.into(), Style::new().fg(Color::Cyan))],
                    action: Some(Action::Judge(choice)),
                });
            }
            let about = text(d, "about");
            if !about.is_empty() {
                rows.push(Row::blank());
                rows.extend(wrap(&about, width).into_iter().map(Row::plain));
            }
        }
        if let Some(doc) = d["doc"].as_str().filter(|d| !d.trim().is_empty()) {
            rows.push(Row::blank());
            rows.extend(doc_rows(doc, width));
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
        // The axioms it rests on, each opening as any declaration does. Those not accepted
        // come first, with what they say; the accepted go last, a line each.
        let room = self.layout().0.get(1).map_or(40, |r| r.width as usize).saturating_sub(2);
        let mut axioms: Vec<(Verdict, &Value)> = list(d, "axiomDeps")
            .iter()
            // An axiom rests on itself, which need not be said.
            .filter(|a| a["id"] != d["id"])
            .map(|a| (self.policy.verdict(&text(a, "rule"), &text(a, "axiomClass")), a))
            .collect();
        axioms.sort_by(|a, b| a.0.cmp(&b.0).then(text(a.1, "name").cmp(&text(b.1, "name"))));
        let axiom_row = |verdict: Verdict, a: &Value| -> Row {
            let it = item(a);
            let mut spans = vec![
                (verdict.mark().to_string(), verdict.style()),
                (tag(&it.kind).to_string(), verdict.style()),
                (format!(" {}", it.name), Style::new()),
            ];
            let used = 7 + it.name.chars().count();
            if verdict == Verdict::Accepted {
                spans.push((format!("  {}", clip(&gist(a), room.saturating_sub(used + 2))), dim()));
            } else if it.class == "project" {
                spans.push((format!("  {}", self.place(&it.file, it.line)), dim()));
            }
            Row { spans, action: Some(Action::Open(it.id)) }
        };
        let open = axioms.iter().filter(|a| a.0 != Verdict::Accepted).count();
        if open > 0 {
            deps.rows.push(App::header(format!("Rests on axioms that are not accepted ({open})")));
            for (verdict, a) in axioms.iter().filter(|a| a.0 != Verdict::Accepted) {
                deps.rows.push(axiom_row(*verdict, a));
                let mut said = wrap(&gist(a), room.saturating_sub(6).max(20));
                if said.len() > 3 {
                    said.truncate(3);
                    said[2].push_str(" …");
                }
                deps.rows.extend(said.into_iter().map(|l| Row::styled(format!("      {l}"), dim())));
            }
        }
        let group = |deps: &mut Panel, title: &str, items: Vec<Item>| {
            if !items.is_empty() {
                if !deps.rows.is_empty() {
                    deps.rows.push(Row::blank());
                }
                deps.rows.push(App::header(format!("{title} ({})", items.len())));
                deps.rows.extend(items.iter().map(|it| self.link(it, None)));
            }
        };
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
        if axioms.is_empty() {
            if kind != "axiom" {
                deps.rows.push(Row::styled("No axioms.", dim()));
            }
        } else if open < axioms.len() {
            deps.rows.push(App::header(format!("Rests on accepted axioms ({})", axioms.len() - open)));
            for (verdict, a) in axioms.iter().filter(|a| a.0 == Verdict::Accepted) {
                deps.rows.push(axiom_row(*verdict, a));
            }
            deps.rows.push(Row::blank());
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

    // -- The chat -------------------------------------------------------------------------

    /// What is on screen, in words, for Claude.
    fn on_screen(&self) -> String {
        let names = |items: Vec<String>, most: usize| -> String {
            let more = items.len().saturating_sub(most);
            let mut out = items.into_iter().take(most).collect::<Vec<_>>().join(", ");
            if more > 0 {
                out.push_str(&format!(", and {more} more"));
            }
            out
        };
        let of = |vs: &[Value], project: bool| -> Vec<String> {
            vs.iter()
                .filter(|v| !project || text(v, "origin") == "project")
                .map(|v| text(v, "name"))
                .collect()
        };
        let mut out = format!("Project {} at {}\n", self.project(), self.root.display());
        match self.view() {
            View::Home => {
                let pick = |f: &dyn Fn(&Item) -> bool| -> Vec<String> {
                    self.index.iter().filter(|i| self.in_scope(i) && f(i)).map(|i| i.name.clone()).collect()
                };
                let roots = self.top_level();
                if let Some(scope) = &self.scope {
                    out.push_str(&format!(
                        "The overview is narrowed to the module {scope} and the modules in it; the lists below are of those alone.\n"
                    ));
                }
                out.push_str(&format!(
                    "The reader is on the overview. {} declarations, {} of them theorems.\n",
                    pick(&|_| true).len(),
                    pick(&|i| i.kind == "theorem").len(),
                ));
                out.push_str(&format!(
                    "Top-level results (theorems nothing else uses): {}\n",
                    names(roots.iter().map(|i| i.name.clone()).collect(), 40)
                ));
                out.push_str(&format!("Proofs with sorry: {}\n", names(pick(&|i| i.sorry), 40)));
                out.push_str(&format!(
                    "The project's own axioms: {}\n",
                    names(pick(&|i| i.kind == "axiom"), 40)
                ));
            }
            View::Search { query, kind: MODULES, .. } => {
                let found = self.place_matches(query);
                out.push_str(&format!(
                    "The reader is looking through the project's modules for '{query}'. {} match: {}\n",
                    found.len(),
                    names(found.into_iter().map(|p| p.name).collect(), 40)
                ));
            }
            View::Search { query, kind, file } => {
                let found = self.matches(query, *kind, file);
                out.push_str(&format!(
                    "The reader is searching {} for '{query}', showing {}. {} match: {}\n",
                    file.as_deref().unwrap_or("the project"),
                    KINDS[*kind],
                    found.len(),
                    names(found.iter().map(|i| i.name.clone()).collect(), 40)
                ));
            }
            View::Decl(_) => match &self.decl {
                None => out.push_str("The reader opened a declaration that could not be loaded.\n"),
                Some(d) => {
                    out.push_str(&format!(
                        "The reader has this declaration open:\n{} {}\nin {}, lines {} to {}\n",
                        text(d, "kind"),
                        text(d, "name"),
                        text(d, "file"),
                        d["line"].as_u64().unwrap_or(0),
                        d["endLine"].as_u64().unwrap_or(0),
                    ));
                    if d["sorryHere"].as_bool().unwrap_or(false) {
                        out.push_str("Its proof contains sorry.\n");
                    } else if d["sorry"].as_bool().unwrap_or(false) {
                        out.push_str("Something its proof uses contains sorry.\n");
                    }
                    for b in list(d, "binders") {
                        out.push_str(&format!(
                            "{} {} : {}\n",
                            text(b, "kind"),
                            text(b, "name"),
                            text(b, "type")
                        ));
                    }
                    out.push_str(&format!("conclusion: {}\n", text(d, "conclusion")));
                    out.push_str("Source:\n");
                    for (_, l) in self.source.iter().take(300) {
                        out.push_str(l);
                        out.push('\n');
                    }
                    if self.source.len() > 300 {
                        out.push_str(&format!("({} more lines in the file)\n", self.source.len() - 300));
                    }
                    let axioms = list(d, "axiomDeps")
                        .iter()
                        .map(|a| {
                            let verdict = self.policy.verdict(&text(a, "rule"), &text(a, "axiomClass"));
                            format!("{} ({} by the reader)", text(a, "name"), verdict.words())
                        })
                        .collect();
                    let groups = [
                        ("Axioms it rests on", axioms),
                        ("Its proof uses, from the project", of(list(d, "proofDeps"), true)),
                        ("Its statement mentions, from the project", of(list(d, "statementDeps"), true)),
                        ("Used by", of(list(d, "usedBy"), false)),
                    ];
                    for (title, items) in groups {
                        let listed = if items.is_empty() { "nothing".into() } else { names(items, 80) };
                        out.push_str(&format!("{title}: {listed}\n"));
                    }
                }
            },
        }
        out
    }

    /// Sends what was typed to Claude, with the screen if it has changed since Claude last
    /// heard of it.
    fn ask_claude(&mut self) {
        let question = self.chat.input.trim().to_string();
        if question.is_empty() {
            return;
        }
        if self.chat.reply.is_some() {
            self.status = "Claude is still answering (Esc stops it)".into();
            return;
        }
        let screen = self.on_screen();
        let prompt = if screen == self.chat.told {
            question.clone()
        } else {
            format!("<on-screen>\n{screen}</on-screen>\n\n{question}")
        };
        let program = std::env::var("LEAN_ATLAS_CLAUDE").unwrap_or_else(|_| "claude".into());
        let mut command = Command::new(&program);
        command
            .args(["-p", "--output-format", "stream-json", "--verbose", "--include-partial-messages"])
            .args(["--tools", "Read,Grep,Glob"])
            .args(["--append-system-prompt", CHAT_BRIEF]);
        if let Some(session) = &self.chat.session {
            command.args(["--resume", session]);
        }
        let started = command
            .current_dir(&self.root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn();
        self.chat.up = 0;
        let mut child = match started {
            Ok(child) => child,
            Err(e) => {
                let note = format!("could not run {program}: {e}");
                self.chat.said.push((Voice::Note, note));
                return;
            }
        };
        let (mut stdin, stdout, stderr) =
            (child.stdin.take().unwrap(), child.stdout.take().unwrap(), child.stderr.take().unwrap());
        // Written from the side, so a long question cannot hold the screen up.
        std::thread::spawn(move || {
            let _ = stdin.write_all(prompt.as_bytes());
        });
        let (to, heard) = mpsc::channel();
        std::thread::spawn(move || listen(stdout, to));
        let errors = std::thread::spawn(move || {
            let mut said = String::new();
            let _ = std::io::Read::read_to_string(&mut BufReader::new(stderr), &mut said);
            said
        });
        self.chat.reply = Some(Reply { child, heard, errors: Some(errors) });
        self.chat.said.push((Voice::Reader, question));
        self.chat.input.clear();
        self.chat.doing.clear();
        self.chat.told = screen;
    }

    /// Takes in what Claude has said since the last look.
    fn hear(&mut self) {
        let Some(reply) = &self.chat.reply else { return };
        let heard: Vec<Heard> = reply.heard.try_iter().collect();
        for h in heard {
            match h {
                Heard::Session(session) => self.chat.session = Some(session),
                Heard::Text(words) => {
                    self.chat.doing.clear();
                    match self.chat.said.last_mut() {
                        Some((Voice::Claude, so_far)) => so_far.push_str(&words),
                        _ => self.chat.said.push((Voice::Claude, words)),
                    }
                }
                Heard::Doing(doing) => self.chat.doing = doing,
                Heard::Failed(why) => {
                    self.chat.said.push((Voice::Note, why));
                    self.chat.told.clear();
                }
                Heard::End => {
                    let Some(mut reply) = self.chat.reply.take() else { continue };
                    let _ = reply.child.wait();
                    let errors = reply.errors.take().and_then(|e| e.join().ok()).unwrap_or_default();
                    // Nothing came back: Claude's own account of why, if it gave one.
                    if matches!(self.chat.said.last(), Some((Voice::Reader, _))) {
                        let why = errors.trim();
                        let note = if why.is_empty() { "Claude gave no answer." } else { why };
                        self.chat.said.push((Voice::Note, note.to_string()));
                        self.chat.told.clear();
                    }
                    self.chat.doing.clear();
                }
            }
        }
    }

    fn stop_reply(&mut self) {
        if self.chat.reply.take().is_some() {
            self.chat.said.push((Voice::Note, "stopped".into()));
            self.chat.doing.clear();
            self.chat.told.clear();
        }
    }

    fn on_chat_key(&mut self, key: KeyEvent) {
        let chat = &mut self.chat;
        match key.code {
            KeyCode::Esc if chat.reply.is_some() => self.stop_reply(),
            KeyCode::Esc | KeyCode::Tab | KeyCode::BackTab => chat.focused = false,
            KeyCode::Enter => self.ask_claude(),
            KeyCode::Backspace => {
                chat.input.pop();
            }
            KeyCode::Char(c) if !key.modifiers.intersects(KeyModifiers::CONTROL | KeyModifiers::ALT) => {
                chat.input.push(c)
            }
            KeyCode::Up => chat.up += 1,
            KeyCode::Down => chat.up = chat.up.saturating_sub(1),
            KeyCode::PageUp => chat.up += 10,
            KeyCode::PageDown => chat.up = chat.up.saturating_sub(10),
            _ => {}
        }
    }

    fn draw_chat(&mut self, frame: &mut Frame, rect: Rect) {
        let chat = &mut self.chat;
        chat.area = rect;
        let cyan = Style::new().fg(Color::Cyan);
        let border = if chat.focused { cyan } else { dim() };
        let mut block = Block::bordered().border_style(border).title(Span::styled(
            " Chat with Claude ",
            if chat.focused { bold() } else { Style::new() },
        ));
        // Its own buttons, at the right of its first line.
        let buttons = [
            (" clear (^L) ", Action::ChatClear),
            (" move (^P) ", Action::ChatMove),
            (" close (^T) ", Action::ChatToggle),
        ];
        let wide: u16 = buttons.iter().map(|(label, _)| label.chars().count() as u16).sum();
        chat.hits.clear();
        if rect.width > wide + 24 {
            let mut x = rect.x + rect.width - 1 - wide;
            for (label, action) in &buttons {
                let w = label.chars().count() as u16;
                chat.hits.push((x, x + w, action.clone()));
                x += w;
            }
            let labels: Vec<Span> = buttons.iter().map(|(label, _)| Span::styled(*label, cyan)).collect();
            block = block.title_top(Line::from(labels).right_aligned());
        }
        let inner = block.inner(rect);
        let width = inner.width as usize;
        let room = inner.height.saturating_sub(1) as usize;

        let mut lines: Vec<Line> = Vec::new();
        if chat.said.is_empty() {
            let hint = "Ask about what is on screen. Claude is told which declaration you have \
                        open, and can read the project's files; it cannot change them.";
            lines.extend(wrap_as_written(hint, width).into_iter().map(|l| Line::styled(l, dim())));
        }
        for (voice, words) in &chat.said {
            if !lines.is_empty() {
                lines.push(Line::default());
            }
            match voice {
                Voice::Reader => {
                    for (i, l) in wrap_as_written(words, width.saturating_sub(2)).into_iter().enumerate() {
                        let mark = if i == 0 { "› " } else { "  " };
                        lines.push(Line::from(vec![Span::styled(mark, bold().fg(Color::Cyan)), Span::styled(l, cyan)]));
                    }
                }
                Voice::Claude => {
                    lines.extend(wrap_as_written(words.trim(), width).into_iter().map(Line::raw));
                }
                Voice::Note => {
                    let yellow = Style::new().fg(Color::Yellow);
                    lines.extend(wrap_as_written(words.trim(), width).into_iter().map(|l| Line::styled(l, yellow)));
                }
            }
        }
        if chat.reply.is_some() {
            let doing = if chat.doing.is_empty() { "thinking" } else { &chat.doing };
            let shown: String = format!("· {doing} …").chars().take(width).collect();
            lines.push(Line::styled(shown, dim()));
        }
        let most = lines.len().saturating_sub(room);
        chat.up = chat.up.min(most);
        if chat.up > 0 {
            block = block.title_bottom(Span::styled(format!(" ↓ {} more ", chat.up), dim()));
        }
        let shown: Vec<Line> = lines.into_iter().skip(most - chat.up).take(room).collect();
        frame.render_widget(Paragraph::new(shown).block(block), rect);

        // The last line: what is being typed.
        if inner.height > 0 {
            let line = if chat.focused || !chat.input.is_empty() {
                let length = chat.input.chars().count();
                let tail: String = chat.input.chars().skip(length.saturating_sub(width.saturating_sub(3))).collect();
                let mut spans = vec![Span::styled("› ", bold().fg(Color::Cyan)), Span::raw(tail)];
                if chat.focused {
                    spans.push(Span::styled("█", cyan));
                }
                Line::from(spans)
            } else {
                Line::styled("› press c, or click here, to ask", dim())
            };
            let at = Rect::new(inner.x, inner.y + inner.height - 1, inner.width, 1);
            frame.render_widget(Paragraph::new(line), at);
        }
    }

    // -- Doing things ---------------------------------------------------------------------

    /// The module of what the keys are on: a declaration, a file, or a module heading.
    fn focused_module(&self) -> Option<String> {
        match self.focused_action()? {
            Action::ToggleModule(module) | Action::Scope(module) => Some(module),
            Action::Open(id) => self.index.iter().find(|i| i.id == id).map(|i| self.module_name(i)),
            Action::SearchFile(file) => self.index.iter().find(|i| i.file == file).map(|i| self.module_name(i)),
            _ => None,
        }
    }

    /// The overview, one folder wider; past the top, the whole project.
    fn widen(&mut self) {
        self.scope = self.scope.take().and_then(|s| s.rsplit_once('.').map(|(up, _)| up.to_string()));
        self.rebuild();
        self.focus_top(0);
    }

    fn focused_action(&self) -> Option<Action> {
        let (p, row) = self.focus;
        self.panels.get(p).and_then(|p| p.rows.get(row)).and_then(|r| r.action.clone())
    }

    fn focus_action(&mut self, p: usize, target: &Action) -> bool {
        let Some(panel) = self.panels.get_mut(p) else { return false };
        let Some(now) = panel.rows.iter().position(|r| r.action.as_ref() == Some(target)) else {
            return false;
        };
        self.focus = (p, now);
        let height = panel.inner.height.max(1) as usize;
        if now < panel.scroll {
            panel.scroll = now.saturating_sub(1);
        } else if now >= panel.scroll + height {
            panel.scroll = now + 1 - height;
        }
        true
    }

    fn focus_top(&mut self, p: usize) {
        self.focus_first(p);
        if let Some(panel) = self.panels.get_mut(p) {
            panel.scroll = 0;
        }
    }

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
            Action::Scope(scope) => {
                self.scope = Some(scope);
                if matches!(self.view(), View::Home) {
                    self.rebuild();
                    self.focus_top(0);
                } else {
                    self.go(View::Home);
                }
            }
            Action::Editor => self.open_editor(),
            Action::ToggleOutside => {
                self.show_outside = !self.show_outside;
                self.rebuild();
            }
            Action::ToggleModule(module) => {
                if !self.top_expanded.remove(&module) {
                    self.top_expanded.insert(module.clone());
                }
                self.rebuild();
                self.focus_action(0, &Action::ToggleModule(module));
            }
            Action::ToggleAllModules => {
                if !matches!(self.view(), View::Home) || !self.top_by_module {
                    return;
                }
                let chosen = (self.focus.0 == 0).then(|| self.focused_action()).flatten();
                let collapsing = !self.top_expanded.is_empty();
                if collapsing {
                    self.top_expanded.clear();
                } else {
                    for it in &self.index {
                        if it.kind == "theorem" && it.users == 0 {
                            self.top_expanded.insert(self.module_name(it));
                        }
                    }
                }
                self.rebuild();
                if self.focus.0 == 0 {
                    let target = match chosen {
                        Some(Action::Open(ref id)) if collapsing => self
                            .index
                            .iter()
                            .find(|i| &i.id == id)
                            .map(|i| Action::ToggleModule(self.module_name(i))),
                        other => other,
                    };
                    if !target.is_some_and(|t| self.focus_action(0, &t)) {
                        self.focus_top(0);
                    }
                }
            }
            Action::SwitchSide => self.switch_side(),
            Action::ToggleTopGrouping => {
                if !matches!(self.view(), View::Home) {
                    return;
                }
                let chosen = (self.focus.0 == 0).then(|| self.focused_action()).flatten();
                self.top_by_module = !self.top_by_module;
                self.rebuild();
                if self.focus.0 == 0 {
                    let restored = match chosen {
                        Some(Action::Open(ref id)) => {
                            self.focus_action(0, &Action::Open(id.clone()))
                                || self
                                    .index
                                    .iter()
                                    .find(|i| &i.id == id)
                                    .map(|i| Action::ToggleModule(self.module_name(i)))
                                    .is_some_and(|t| self.focus_action(0, &t))
                        }
                        Some(Action::ToggleModule(ref module)) => self
                            .panels
                            .first()
                            .and_then(|p| {
                                p.rows.iter().find_map(|r| match &r.action {
                                    Some(Action::Open(id))
                                        if self
                                            .index
                                            .iter()
                                            .find(|i| &i.id == id)
                                            .is_some_and(|i| self.module_name(i) == *module) =>
                                    {
                                        Some(Action::Open(id.clone()))
                                    }
                                    _ => None,
                                })
                            })
                            .is_some_and(|t| self.focus_action(0, &t)),
                        _ => false,
                    };
                    if !restored {
                        self.focus_top(0);
                    }
                }
            }
            Action::Judge(choice) => self.judge(choice),
            Action::ChatToggle => {
                self.chat.open = !self.chat.open;
                self.chat.focused = self.chat.open;
            }
            Action::ChatClear => {
                // An answer on its way is dropped with the rest; what is being typed stays.
                self.chat.reply = None;
                self.chat.said.clear();
                self.chat.session = None;
                self.chat.told.clear();
                self.chat.doing.clear();
                self.chat.up = 0;
            }
            Action::ChatMove => {
                self.chat.side = match (self.chat.open, self.chat.side) {
                    (false, side) => side,
                    (true, Side::Right) => Side::Left,
                    (true, Side::Left) => Side::Bottom,
                    (true, Side::Bottom) => Side::Right,
                };
                self.chat.open = true;
            }
            Action::Quit => self.quit = true,
        }
    }

    /// The axiom the keys judge: the one chosen in a list, or else the one that is open.
    fn axiom_in_hand(&self) -> Option<Item> {
        let (p, row) = self.focus;
        let chosen = self.panels.get(p).and_then(|p| p.rows.get(row)).and_then(|r| r.action.as_ref());
        if let Some(Action::Open(id)) = chosen {
            let listed = self
                .decl
                .iter()
                .flat_map(|d| list(d, "axiomDeps"))
                .find(|a| &a["id"] == id)
                .map(item)
                .or_else(|| self.index.iter().find(|i| &i.id == id).cloned());
            if let Some(it) = listed.filter(|it| it.kind == "axiom") {
                return Some(it);
            }
        }
        self.decl.as_ref().map(item).filter(|it| it.kind == "axiom")
    }

    fn judge(&mut self, choice: Option<bool>) {
        let Some(it) = self.axiom_in_hand() else {
            self.status = "choose an axiom first".into();
            return;
        };
        self.status = match self.policy.choose(&it.rule, &it.class, choice) {
            Ok(()) => format!(
                "{} is {}{} · kept in {}",
                it.rule,
                self.policy.verdict(&it.rule, &it.class).words(),
                if choice.is_none() { ", the default" } else { "" },
                self.policy.place()
            ),
            Err(e) => e,
        };
        // The lists are in order of verdict, so the axiom may have moved: the choice stays
        // on it.
        let p = self.focus.0;
        let chosen = self.focused_action();
        self.rebuild();
        if let Some(target @ Action::Open(_)) = chosen {
            self.focus_action(p, &target);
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
        if key.modifiers.contains(KeyModifiers::CONTROL) {
            match key.code {
                KeyCode::Char('t') => return self.act(Action::ChatToggle),
                KeyCode::Char('p') => return self.act(Action::ChatMove),
                KeyCode::Char('l') if self.chat.open => return self.act(Action::ChatClear),
                _ => {}
            }
        }
        if self.chat.open && self.chat.focused {
            return self.on_chat_key(key);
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
            KeyCode::Esc if matches!(self.view(), View::Home) && self.scope.is_some() => {
                return self.widen();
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
            KeyCode::Char('m') => self.act(Action::ToggleTopGrouping),
            KeyCode::Char('z') => self.act(Action::ToggleAllModules),
            KeyCode::Char('x') => self.act(Action::SwitchSide),
            KeyCode::Char('s') => {
                if let Some(module) = self.focused_module() {
                    self.act(Action::Scope(module));
                }
            }
            KeyCode::Char('y') => self.judge(Some(true)),
            KeyCode::Char('n') => self.judge(Some(false)),
            KeyCode::Char('u') => self.judge(None),
            KeyCode::Char('c') => {
                self.chat.open = true;
                self.chat.focused = true;
            }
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
        if self.chat.contains(x, y) {
            match mouse.kind {
                MouseEventKind::Down(MouseButton::Left) => {
                    self.chat.focused = true;
                    let on_title = y == self.chat.area.y;
                    let hit = self.chat.hits.iter().find(|(a, b, _)| on_title && x >= *a && x < *b);
                    if let Some(action) = hit.map(|h| h.2.clone()) {
                        self.act(action);
                    }
                }
                MouseEventKind::ScrollUp => self.chat.up += 3,
                MouseEventKind::ScrollDown => self.chat.up = self.chat.up.saturating_sub(3),
                _ => {}
            }
            return;
        }
        if matches!(mouse.kind, MouseEventKind::Down(MouseButton::Left)) && y != 0 {
            self.chat.focused = false;
        }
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
            Event::Paste(pasted) if self.chat.open && self.chat.focused => {
                self.chat.input.extend(pasted.chars().map(|c| if c.is_control() { ' ' } else { c }));
            }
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
            (" Chat (c) ", Action::ChatToggle),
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
                let count =
                    |f: &dyn Fn(&Item) -> bool| self.index.iter().filter(|i| self.in_scope(i) && f(i)).count();
                let mut files: Vec<&String> =
                    self.index.iter().filter(|i| self.in_scope(i)).map(|i| &i.file).collect();
                files.sort();
                files.dedup();
                // The Lean the project is pinned to, as its `lean-toolchain` names it.
                let lean = std::fs::read_to_string(self.root.join("lean-toolchain")).unwrap_or_default();
                let lean = lean.trim().rsplit(':').next().unwrap_or("").to_string();
                let lean = if lean.is_empty() { String::new() } else { format!(" Lean {lean} ·") };
                let mut line = vec![Span::styled(format!(" {} ", self.project()), bold())];
                if let Some(scope) = &self.scope {
                    line.push(Span::styled(format!("› {scope} "), bold().fg(Color::Cyan)));
                    line.push(Span::styled("(Esc: wider) ·", dim()));
                }
                line.push(Span::styled(
                    format!(
                        "{lean} {} files · {} theorems · {} definitions · {} axioms · {} with sorry",
                        files.len(),
                        count(&|i| i.kind == "theorem"),
                        count(&|i| matches!(i.kind.as_str(), "def" | "instance" | "opaque")),
                        count(&|i| i.kind == "axiom"),
                        count(&|i| i.sorry),
                    ),
                    dim(),
                ));
                Line::from(line)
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
        let (areas, chat_area) = self.layout();
        let focus = self.focus;
        let in_chat = self.chat.open && self.chat.focused;
        for (i, (panel, rect)) in self.panels.iter_mut().zip(areas).enumerate() {
            let focused = focus.0 == i && !in_chat;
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

        if let Some(rect) = chat_area {
            self.draw_chat(frame, rect);
        }

        // The last line: the keys, and what was last said.
        let keys = match self.view() {
            _ if in_chat => " Enter: send · Esc: back to the proofs · ↑↓: scroll · ^L: clear the chat · ^P: move it · ^T: close it",
            View::Search { .. } => " type to filter · ↑↓ choose · Enter open · Tab kind · Esc back · ^T chat",
            View::Decl(_) => " click or ↑↓ Enter: open · Tab: panel · ←/→: back/forward · o: editor · a: outside · y/n/u: judge an axiom · /: search · c: chat · q: quit",
            View::Home => " Enter: open/fold · m: by module · z: fold all · s: narrow · Tab: panel · y/n/u: judge · /: search · c: chat · q: quit",
        };
        // What was last said comes first: the keys can fill the line.
        let mut footer = Vec::new();
        if !self.status.is_empty() {
            footer.push(Span::styled(format!(" {}  ", self.status), Style::new().fg(Color::Yellow)));
        }
        footer.push(Span::styled(keys, dim()));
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
            Some(("wait", "chat")) => {
                // Until Claude has answered.
                while app.chat.reply.is_some() {
                    std::thread::sleep(Duration::from_millis(50));
                    app.hear();
                }
                Vec::new()
            }
            Some(("key", name)) if name.starts_with("ctrl-") => {
                let c = name.chars().nth(5).ok_or("key")?;
                vec![Event::Key(KeyEvent::new(KeyCode::Char(c), KeyModifiers::CONTROL))]
            }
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
        if let Some(keep) = app.reload.take() {
            app.restart(keep)?;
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
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--help" || a == "-h") {
        println!("usage: lean-atlas [--keep module]... [target]\n\nOpens the project the working directory is in. A target is File.lean:line,\na name, or the end of a name; without one, the overview opens.\n\nWhere modules cannot be loaded together, --keep keeps the side of the module named: one\nthat clashes, or one that uses it. In the app, x switches sides.");
        return Ok(());
    }
    // The modules after each `--keep`, which go to the script.
    let mut keep = Vec::new();
    while let Some(i) = args.iter().position(|a| a == "--keep") {
        let module = args.get(i + 1).cloned().ok_or("--keep needs a module")?;
        keep.push(module);
        args.drain(i..i + 2);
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
    let mut app = App::new(Server::start(&root, &keep)?, root, keep)?;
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
    let _ = execute!(std::io::stdout(), EnableMouseCapture, EnableBracketedPaste);
    if let Ok(size) = terminal.size() {
        app.size = (size.width, size.height);
    }
    app.load();
    let result = loop {
        if let Err(e) = terminal.draw(|f| app.draw(f)) {
            break Err(e.to_string());
        }
        // While Claude answers, the screen keeps up with it between the reader's events.
        let waiting = app.chat.reply.is_some();
        let ready = !waiting || event::poll(Duration::from_millis(80)).unwrap_or(true);
        if ready {
            match event::read() {
                Ok(event) => app.on_event(event),
                Err(e) => break Err(e.to_string()),
            }
        }
        app.hear();
        // The screen says the project is loading before it is.
        if let Some(keep) = app.reload.take() {
            if let Err(e) = terminal.draw(|f| app.draw(f)) {
                break Err(e.to_string());
            }
            if let Err(e) = app.restart(keep) {
                break Err(e);
            }
        }
        if app.quit {
            break Ok(());
        }
    };
    let _ = execute!(std::io::stdout(), DisableBracketedPaste, DisableMouseCapture);
    ratatui::restore();
    result
}

fn main() {
    if let Err(e) = run() {
        eprintln!("lean-atlas: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_app(items: Vec<Item>) -> App {
        let mut child = Command::new("/bin/cat")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        let server = Server {
            child,
            stdin,
            stdout,
            notes: Arc::new(Mutex::new(Vec::new())),
            next: 0,
        };
        let by_name = items.iter().enumerate().map(|(i, it)| (it.name.clone(), i)).collect();
        let mut app = App {
            server,
            root: PathBuf::from("/tmp/proj"),
            index: items,
            by_name,
            history: vec![View::Home],
            pos: 0,
            decl: None,
            source: Vec::new(),
            show_outside: false,
            top_by_module: false,
            top_expanded: HashSet::new(),
            keep: Vec::new(),
            clashes: Vec::new(),
            reload: None,
            scope: None,
            panels: Vec::new(),
            focus: (0, 0),
            size: (120, 40),
            header_hits: Vec::new(),
            chat: Chat::new(),
            policy: Policy {
                path: PathBuf::from("/tmp/axioms.json"),
                project: "/tmp/proj".into(),
                choices: json!({}),
                broken: None,
            },
            status: String::new(),
            quit: false,
        };
        app.rebuild();
        app.focus_first(0);
        app
    }

    fn thm(module: &str, name: &str, depth: u64, cone: u64, line: u64, users: u64) -> Item {
        Item {
            id: json!([module, name]),
            name: format!("{module}.{name}"),
            kind: "theorem".into(),
            module: module.into(),
            file: format!("/tmp/proj/{}.lean", module.replace('.', "/")),
            line,
            users,
            depth,
            cone,
            sorry: false,
            class: String::new(),
            rule: String::new(),
            compiled: String::new(),
        }
    }

    fn render_lines(app: &mut App) -> Vec<String> {
        let mut terminal = Terminal::new(TestBackend::new(app.size.0, app.size.1)).unwrap();
        terminal.draw(|f| app.draw(f)).unwrap();
        let buf = terminal.backend().buffer();
        (0..app.size.1)
            .map(|y| (0..app.size.0).map(|x| buf[(x, y)].symbol()).collect::<String>().trim_end().to_string())
            .collect()
    }

    #[test]
    fn fold_top_level_by_module() {
        let mut app = test_app(vec![
            thm("ModA", "thm1", 5, 20, 10, 0),
            thm("ModA", "thm2", 2, 30, 20, 0), // shallower than thm1, but rests on more
            thm("ModB", "thm1", 8, 50, 5, 0),
            thm("ModA", "helper", 1, 0, 3, 2), // used -> not top-level
        ]);

        // Starts flat, those that rest on the most first, whatever their depth.
        let screen = render_lines(&mut app).join("\n");
        assert!(!screen.contains("▸ ModB"), "{screen}");
        assert!(screen.find("ModB.thm1").unwrap() < screen.find("ModA.thm2").unwrap(), "{screen}");
        assert!(screen.find("ModA.thm2").unwrap() < screen.find("ModA.thm1").unwrap(), "{screen}");

        // `m` groups by module: collapsed, ordered by their top theorem (ModB before ModA).
        app.on_key(KeyEvent::new(KeyCode::Char('m'), KeyModifiers::NONE));
        let screen = render_lines(&mut app).join("\n");
        assert!(screen.contains("▸ ModB  1 theorem · top: thm1"), "{screen}");
        assert!(screen.contains("▸ ModA  2 theorems · top: thm2"), "{screen}");
        assert!(!screen.contains("ModB.thm1"), "{screen}");
        assert!(!screen.contains("ModA.thm1"), "{screen}");
        assert!(screen.find("▸ ModB").unwrap() < screen.find("▸ ModA").unwrap());

        // Enter expands focused module (ModB) and keeps focus on ModB.
        app.on_key(KeyEvent::new(KeyCode::Enter, KeyModifiers::NONE));
        let screen = render_lines(&mut app).join("\n");
        assert!(screen.contains("▾ ModB  1 theorem · top: thm1"), "{screen}");
        assert!(screen.contains("ModB.thm1"), "{screen}");
        assert!(!screen.contains("ModA.thm1"), "{screen}");
        assert_eq!(
            app.panels[0].rows[app.focus.1].action,
            Some(Action::ToggleModule("ModB".into()))
        );

        // `z` collapses all when at least one module is expanded.
        app.on_key(KeyEvent::new(KeyCode::Char('z'), KeyModifiers::NONE));
        let screen = render_lines(&mut app).join("\n");
        assert!(screen.contains("▸ ModB"), "{screen}");
        assert!(!screen.contains("ModB.thm1"), "{screen}");

        // `z` again expands all modules.
        app.on_key(KeyEvent::new(KeyCode::Char('z'), KeyModifiers::NONE));
        let screen = render_lines(&mut app).join("\n");
        let top_text: String = app.panels[0]
            .rows
            .iter()
            .map(|r| r.spans.iter().map(|(s, _)| s.as_str()).collect::<String>())
            .collect::<Vec<_>>()
            .join("\n");
        assert!(screen.contains("▾ ModB"), "{screen}");
        assert!(screen.contains("▾ ModA"), "{screen}");
        assert!(top_text.contains("ModB.thm1"), "{top_text}");
        assert!(top_text.contains("ModA.thm1"), "{top_text}");
        assert!(top_text.contains("ModA.thm2"), "{top_text}");
        assert!(!top_text.contains("ModA.helper"), "{top_text}");
        assert!(screen.contains("q: quit"), "{screen}");

        // Move focus onto ModB.thm1, then collapse all -> focus lands on parent ModB.
        app.step(true);
        assert_eq!(
            app.panels[0].rows[app.focus.1].action,
            Some(Action::Open(json!(["ModB", "thm1"])))
        );
        app.on_key(KeyEvent::new(KeyCode::Char('z'), KeyModifiers::NONE));
        assert_eq!(
            app.panels[0].rows[app.focus.1].action,
            Some(Action::ToggleModule("ModB".into()))
        );

        // Move focus onto ModA, switch to flat mode -> focus lands on ModA's top theorem.
        app.step(true);
        assert_eq!(app.focused_action(), Some(Action::ToggleModule("ModA".into())));
        app.on_key(KeyEvent::new(KeyCode::Char('m'), KeyModifiers::NONE));
        let screen = render_lines(&mut app).join("\n");
        assert!(!screen.contains("▸ ModB"), "{screen}");
        assert!(screen.contains("ModB.thm1"), "{screen}");
        assert!(screen.contains("ModA.thm1"), "{screen}");
        assert_eq!(app.focused_action(), Some(Action::Open(json!(["ModA", "thm2"]))));

        // Switching back to grouped mode returns focus to ModA.
        app.on_key(KeyEvent::new(KeyCode::Char('m'), KeyModifiers::NONE));
        let screen = render_lines(&mut app).join("\n");
        assert!(screen.contains("▸ ModB"), "{screen}");
        assert_eq!(app.focused_action(), Some(Action::ToggleModule("ModA".into())));
    }

    #[test]
    fn narrow_the_overview_to_a_module() {
        let key = |c| KeyEvent::new(c, KeyModifiers::NONE);
        let mut app = test_app(vec![
            thm("A.B.X", "t", 1, 10, 1, 0),
            thm("A.B.Y", "t", 1, 20, 1, 0),
            thm("A.C", "t", 1, 30, 1, 0),
            thm("AB", "t", 1, 40, 1, 0), // shares a beginning with `A`, but is not in it
        ]);
        let tops = |app: &App| -> Vec<String> { app.top_level().iter().map(|i| i.name.clone()).collect() };

        // The search lists modules and folders as a tree when nothing is typed.
        app.on_key(key(KeyCode::Char('/')));
        for _ in 0..MODULES {
            app.on_key(key(KeyCode::Tab));
        }
        let names: Vec<String> = app.places().into_iter().map(|p| p.name).collect();
        assert_eq!(names, ["A", "A.B", "A.B.X", "A.B.Y", "A.C", "AB"]);
        let screen = render_lines(&mut app).join("\n");
        assert!(screen.contains("A  3 modules · 3 top-level"), "{screen}");
        assert!(screen.contains("    X  1 top-level"), "{screen}");
        assert!(!screen.contains("0 top-level"), "{screen}");

        // Typing narrows it, and Enter shows only that module on the overview.
        for c in "b y".chars() {
            app.on_key(key(KeyCode::Char(c)));
        }
        let screen = render_lines(&mut app).join("\n");
        assert!(screen.contains("A.B.Y  1 top-level"), "{screen}");
        assert!(!screen.contains("A.B.X"), "{screen}");
        app.on_key(key(KeyCode::Enter));
        assert!(matches!(app.view(), View::Home));
        assert_eq!(tops(&app), ["A.B.Y.t"]);
        let screen = render_lines(&mut app).join("\n");
        assert!(screen.contains("› A.B.Y (Esc: wider)"), "{screen}");
        assert!(screen.contains("Top-level results in A.B.Y"), "{screen}");

        // Esc widens one folder at a time, then to the whole project.
        app.on_key(key(KeyCode::Esc));
        assert_eq!(tops(&app), ["A.B.Y.t", "A.B.X.t"]);
        app.on_key(key(KeyCode::Esc));
        assert_eq!(tops(&app), ["A.C.t", "A.B.Y.t", "A.B.X.t"]);
        app.on_key(key(KeyCode::Esc));
        assert_eq!(app.scope, None);
        assert_eq!(tops(&app).len(), 4);

        // `s` narrows to the module of the theorem the keys are on.
        app.focus_top(0);
        assert_eq!(app.focused_action(), Some(Action::Open(json!(["AB", "t"]))));
        app.on_key(key(KeyCode::Char('s')));
        assert_eq!(app.scope.as_deref(), Some("AB"));
        assert_eq!(tops(&app), ["AB.t"]);
    }

    #[test]
    fn search_by_module_and_name() {
        let named = |module: &str, name: &str| Item { name: name.into(), ..thm(module, "x", 1, 1, 1, 0) };
        let app = test_app(vec![
            named("Proj.Sub.Arm", "Proj.Sub.Arm.main_result"),
            named("Kraken.X64.Examples.Examples", "move_2_regs_to_heap_correct"),
            named("Kraken.X64.Sep", "Sep.load_sep"),
        ]);
        let found = |q: &str| -> Vec<String> { app.matches(q, 0, &None).iter().map(|i| i.name.clone()).collect() };
        let paths: Vec<String> = app.index.iter().map(|i| app.module_path(i)).collect();
        assert_eq!(
            paths,
            [
                "Proj.Sub.Arm.main_result",
                "Kraken.X64.Examples.Examples.move_2_regs_to_heap_correct",
                "Kraken.X64.Sep.load_sep",
            ]
        );
        assert_eq!(found("Proj.Sub.Arm.main_result"), ["Proj.Sub.Arm.main_result"]);
        assert_eq!(found("Examples.move_2"), ["move_2_regs_to_heap_correct"]);
        assert_eq!(found("x64.sep.load"), ["Sep.load_sep"]);
        assert_eq!(found("x64 heap"), ["move_2_regs_to_heap_correct"]);
        assert!(found("Arm.move").is_empty());
    }

    #[test]
    fn switch_sides() {
        let mut app = test_app(vec![thm("A", "t", 1, 1, 1, 0)]);
        app.switch_side();
        assert_eq!(app.reload, None);
        app.clashes = vec![Clash { kept: "X64".into(), others: vec!["Arm".into()] }];
        app.keep = vec!["Other".into(), "X64".into()];
        app.rebuild();
        let row = &app.panels[1].rows[0];
        assert_eq!(row.action, Some(Action::SwitchSide));
        // The other side replaces this one; what is kept elsewhere stays.
        app.act(Action::SwitchSide);
        assert_eq!(app.reload.take(), Some(vec!["Other".to_string(), "Arm".to_string()]));
        // With the other side loaded, the switch goes back.
        app.clashes = vec![Clash { kept: "Arm".into(), others: vec!["X64".into()] }];
        app.keep = vec!["Other".into(), "Arm".into()];
        app.switch_side();
        assert_eq!(app.reload, Some(vec!["Other".to_string(), "X64".to_string()]));
    }

    #[test]
    fn docstrings_read_as_text() {
        let as_text = |rows: &[Row]| -> Vec<String> {
            rows.iter().map(|r| r.spans.iter().map(|(t, _)| t.as_str()).collect::<String>()).collect()
        };
        let doc = "**The end theorems hold.** For `f x`, see\n`g`.\n\n- one *thing*\n  goes on\n- `two`\n\n# Notes\n```\nlet  x := 1\n```\nand a * b.";
        let rows = doc_rows(doc, 30);
        assert_eq!(
            as_text(&rows),
            [
                "The end theorems hold. For f",
                "x, see g.",
                "",
                "• one thing goes on",
                "• two",
                "",
                "Notes",
                "  let  x := 1",
                "and a * b.",
            ]
        );
        // The marks are gone, and the text keeps the style they gave it.
        let strong = rows[0].spans.iter().find(|(t, _)| t == "The").unwrap().1;
        assert!(strong.add_modifier.contains(Modifier::BOLD));
        let code = rows[1].spans.iter().find(|(t, _)| t == "g").unwrap().1;
        assert_eq!(code.fg, Some(Color::Cyan));
        let plain = rows[1].spans.iter().find(|(t, _)| t == ", see" || t == ",").unwrap().1;
        assert_eq!(plain.fg, None);
    }
}
