# start here — lean-first native soft(er)space guide

anyone building on `softspace`, `softerspace`, `pbit`, `liquidlight`, `softshell`, `highwayman`, or `pulsar` starts from the mathematics. follow steps 0 through 4 in order.

## step 0 — install lean 4.35.0 and verify the spine

```sh
elan toolchain install leanprover/lean4:v4.35.0
make verify
```

start with the laws for your model. use `nat` and `int` for unbounded inputs and prove the exact width of each native representation. check observational faithfulness, reversal, cavity confinement and strip-ablation soundness before lowering the model. the [module ledger](readme.md#lean-4350-specification-spine) lists the axiom dependencies for each proof that uses native evaluation.

## step 1 — adopt the lock in your repository

copy `locks/generic.json` to `architecture-lock.json` at the root of your project and copy `lean/{policy,algebra,reverse_uno,jolt_spec,cavity_core,intent_header}.lean` into `proofs/lean/`.

```sh
python3 tools/colony-strip-gate audit /path/to/your-repo
python3 tools/colony-strip-gate cavity /path/to/your-repo
python3 tools/colony-strip-gate lowercase /path/to/your-repo
```

## step 2 — build strictly inside the reversible particle cavity

bind your lean model to `leanonme.cavity_core.unified_cavity` and `leanonme.cavity_core.cavity_transition`. generic `list`-based continuations, destructive `.tail` undo, irreversible key-overwrite stores, and standalone host dispatchers violate theorems `c1` through `c3` and fail `colony-strip-gate cavity`.

## step 3 — execute one 8-phase card at a time

1. `model`: write the executable lean model over the full unbounded domain (`nat` and `int`, never a compiler width or artificial cap).
2. `proof`: prove refinement, contraction, reversibility, and standard-axiom closure on `lean 4.35.0` under `-DwarningAsError=true`.
3. `native1`, `native2`, `native3`: lower the checked operations into freestanding `c11`, `metal`, `cuda`, or `0`-import `wasm32-simd128` and verify differential vectors against lean.
4. `retire`: remove every displaced conventional solver, fallback switch, proxy table, and host buffer from every shipping entrypoint.
5. `positive`: measure across at least a `100x` scale span and verify flat resident arena scaling (`<= 1.0000x`).
6. `witness`: inject the predicted fault into a disposable copy, verify exact rejection, remove the fault, and confirm a clean rerun.

## step 4 — pin intent continuity and keep every surface lowercase

initialize a sha-256 dual-ledger `idekontrakt`, append refinements while keeping original intent immutable, verify fail-closed continuity, emit the single-line anti-drift header, and validate closed-lexicon `t-line` work orders with `tools/colony-intent-header`:

```sh
python3 tools/colony-intent-header init --intent "build reversible kernel" --criteria "make verify passes" --rules architecture-lock.json --out intent.json
python3 tools/colony-intent-header refine --contract intent.json --discovery "bind transition to unified_cavity"
python3 tools/colony-intent-header verify --contract intent.json --rules architecture-lock.json
python3 tools/colony-intent-header header --contract intent.json --rules architecture-lock.json
python3 tools/colony-intent-header pack-tline --round model proof --done verify --next native1
```

set `COLONY_INTENT_CONTRACT=intent.json` so `tools/colony-boundary-hook` injects live `rule_lock_sha256`, `cavity_core_sha256`, `original_intent_sha256`, and `continuity_sha256` digests at the top of every prompt turn.

all filenames, headings, prose, commit messages, captions, and published surfaces stay strictly lowercase.
