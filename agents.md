# agents

read `start-here.md`, `architecture-lock.json`, and `lean/check_all.lean` before changing any file.

1. program and prove every change in `lean 4.35.0` first (`make lean`, zero `sorry`, standard axioms only, `-DwarningAsError=true`).
2. bind every stateful model to `leanonme.cavity_core` (`unified_cavity` and `cavity_transition`: reversible `pass_h`, `pbit`, `liquidlight`, and `softshell` on one committed generation with zero exterior history).
3. keep all filenames, markdown prose, headings, descriptions, captions, and commit messages strictly lowercase (`make lowercase`).
4. run `make verify` before every commit.
