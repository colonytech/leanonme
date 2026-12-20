# agents

read `start-here.md`, `architecture-lock.json`, and `lean/check_all.lean` before making any change.

1. program and prove every change in `lean 4.35.0` first (`make lean`, zero `sorry`, standard axioms only, `-DwarningAsError=true`).
2. keep all filenames, markdown prose, headings, repo descriptions, captions, and commit messages strictly lowercase (`make lowercase`).
3. run `make verify` before every commit (`lean` kernel check, `colony-strip-gate audit`, and `colony-strip-gate lowercase`).
4. preserve external-first storage on `/volumes/colonytech/working/` and never stage large artifacts on internal ssd.
