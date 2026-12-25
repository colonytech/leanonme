# agents

read `start-here.md`, `architecture-lock.json`, and `lean/check_all.lean` before changing any file.

1. program and prove every change in `lean 4.35.0` first (`make lean`, zero `sorry`, standard axioms only, `-DwarningAsError=true`).
2. bind every stateful model to `leanonme.cavity_core` (`unified_cavity` and `cavity_transition`: reversible `pass_h`, `pbit`, `liquidlight`, and `softshell` on one committed generation with zero exterior history).
3. keep all filenames, markdown prose, headings, descriptions, captions, and commit messages strictly lowercase (`make lowercase`).
4. run `make verify` before every commit.

## agent note (short form for reviewers)

The 13 Lean 4.35.0 modules, 146 axiom-checked theorems, and S0-S8 mechanical build gates represent the active verification spine pinned across the current repositories.

The lean-first discipline itself, binding full-domain reversible cavity specifications directly to bit-exact native and zero-import WASM targets with zero fallback paths, applies across any domain added to the stack.
