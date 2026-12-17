# Lean Atlas

Explore the proofs of a Lean 4 project from the theorem you are looking at: its hypotheses and
conclusion, what its statement and its proof depend on, what depends on it, and the axioms it
rests on.

It reads a project's build output, so the project needs no change: no `require`, no `import`.
It runs with the project's own Lean, whichever version that is.

Status: early. Tried on two projects, on Lean 4.25 and 4.36.

## Use

Build the project (`lake build`), then, anywhere inside it:

    lean-atlas

This opens the app on an overview: the theorems nothing else in the project uses, the proofs
with `sorry` and the project's own axioms, the most-used lemmas, and the files. The theorems
nothing uses come first by how many of the project's declarations they rest on in all, which
brings the main results to the top; the longest chain of them is shown beside. Click a
theorem, or choose it with the arrows and Enter, to see its statement and source beside what
it depends on and what uses it; each of those opens in turn.

| Key | Does |
|---|---|
| click, or ↑ ↓ and Enter | open |
| ← →, or Backspace | back and forward |
| Tab | the next panel |
| mouse wheel, PageUp, PageDown | scroll |
| `/` | search by name, or by module and name (`Examples.move_2`); Tab chooses what to look for, modules among them |
| `g` | the overview |
| `o` | open the declaration in the editor (`cursor` or `code`; set `LEAN_ATLAS_EDITOR` for another) |
| `a` | show what comes from outside the project |
| `m` | group top-level results by module, or show them flat |
| `z` | expand or collapse all modules in top-level results |
| `x` | where modules cannot be loaded together, load the project again with the other side |
| `s` | show on the overview only the module of the chosen row; Esc widens it a folder at a time |
| `y`, `n`, `u` | accept the chosen axiom, reject it, or go back to the default |
| `c` | open the chat and type in it |
| Ctrl+T | open or close the chat |
| Ctrl+P | move the chat: lower right, lower left, bottom |
| Ctrl+L | clear the chat and start a new conversation |
| `q` | quit |

The chat asks Claude about what is on screen: it is told which declaration is open, with its
statement, source and dependencies, and may read the project's files but not change them. It
needs the [`claude`](https://claude.com/claude-code) command, and runs it in the project; set
`LEAN_ATLAS_CLAUDE` for another program. Enter sends, Esc returns to the proofs, or stops an
answer that is still coming.

### Axioms

A declaration's page lists every axiom it rests on, Lean's own included. Each opens like any
other declaration, and says what it is: Lean's standard axioms in a sentence, a project's
axiom by its note or its statement, and for `native_decide` and `bv_decide` the statement
that was taken on the word of compiled code.

Each axiom is accepted (green ✓), not accepted (red ✗) or not reviewed (yellow ?). To begin
with, `propext`, `Classical.choice` and `Quot.sound` are accepted; `sorry` and whatever rests
on compiled code (`native_decide`, `bv_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`) are
not; a project's own axioms are not reviewed. Choose an axiom in a list, or open it, and
press `y`, `n` or `u` to change that. `native_decide` and `bv_decide` are each judged as a
whole, not statement by statement. The overview lists the proofs that use them until they
are accepted.

The choices are kept in `~/.config/lean-atlas/axioms.json`. Those about Lean's axioms and the
tactics hold in every project; those about a project's own axioms are filed under its
directory.

Before Lean stated an axiom for each use of the two tactics (4.25 does not, 4.36 does), both
rested on `Lean.ofReduceBool`, and that is the axiom listed. The overview still says which
tactic a proof used.

`lean-atlas ui <target>` opens the app at a declaration. The declaration on screen is written
to `.lake/lean-atlas/focus.json`, for other tools to read.

The same answers as text:

    lean-atlas show Some/File.lean:120      # the declaration at a line
    lean-atlas show my_theorem              # by name, or by the end of a name
    lean-atlas tree my_theorem --depth 3    # the project's theorems its proof uses, and theirs
    lean-atlas tree my_theorem --up         # the theorems that use it
    lean-atlas list Some/File.lean          # the declarations of a file

Add `--json` for the answer as data, and `--all` to list what comes from outside the project.

## Install

It runs on macOS and Linux. You need:

- Lean's `lake`, through [elan](https://github.com/leanprover/elan). Any project you open
  already needs it.
- Rust's `cargo`, through [rustup](https://rustup.rs), to build the app.
- bash.

Then:

    git clone https://github.com/dhsorens/lean-atlas
    cd lean-atlas/tui
    cargo build --release
    mkdir -p ~/.local/bin
    ln -s "$PWD/../bin/lean-atlas" ~/.local/bin/lean-atlas

If `lean-atlas` is not found afterwards, `~/.local/bin` is not on your path: add
`export PATH="$HOME/.local/bin:$PATH"` to your shell's startup file.

To update, `git pull` in the clone and run `cargo build --release` in `tui` again. The link
keeps pointing at the clone, so do not move or delete it.

To try it, go into any Lean project, run `lake build`, then `lean-atlas`.

## How it works

`bin/lean-atlas` finds the project's lakefile and runs `lean/Atlas.lean` there with
`lake env lean --run`. The script loads every built module of the project and reads the
declarations from the environment.

What follows from that:

- It shows the last build. A theorem written since then appears after the next `lake build`.
- Modules that are not built, or that import one that is not, are left out, and the command
  says how many.
- Two modules that declare the same name (two programs, each with a `main`) cannot be loaded
  together. The one more of the project uses is kept, and what uses the other is left out:
  `x` in the app loads the project again with the other kept, and `--keep <module>` chooses
  from the start, by a module that clashes or one that uses it.
- Proofs the elaborator set aside (`foo._proof_1`), matchers and equation lemmas are read as
  part of the declaration they were made for.

`lean-atlas serve` keeps the project loaded and answers requests on standard input, one JSON
object per line, for front ends.

## Contributing

Issues and pull requests from forks are welcome.

## Licence

Apache 2.0.
