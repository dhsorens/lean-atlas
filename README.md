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
with `sorry` and the project's own axioms, the most-used lemmas, and the files. Click a
theorem, or choose it with the arrows and Enter, to see its statement and source beside what
it depends on and what uses it; each of those opens in turn.

| Key | Does |
|---|---|
| click, or ↑ ↓ and Enter | open |
| ← →, or Backspace | back and forward |
| Tab | the next panel |
| mouse wheel, PageUp, PageDown | scroll |
| `/` | search by name |
| `g` | the overview |
| `o` | open the declaration in the editor (`cursor` or `code`; set `LEAN_ATLAS_EDITOR` for another) |
| `a` | show what comes from outside the project |
| `q` | quit |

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
  together; one is left out.
- Proofs the elaborator set aside (`foo._proof_1`), matchers and equation lemmas are read as
  part of the declaration they were made for.

`lean-atlas serve` keeps the project loaded and answers requests on standard input, one JSON
object per line, for front ends.

## Contributing

Issues and pull requests from forks are welcome.

## Licence

Apache 2.0.
