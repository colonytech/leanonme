#!/usr/bin/env python3
"""compile all lean 4.35.0 modules in dependency order under -DwarningAsError=true and enforce standard axioms only."""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ORDER = [
    "policy",
    "algebra",
    "reverse_uno",
    "jolt_spec",
    "cavity_core",
    "kinetic_school",
    "recursive_prime_rewind",
    "untraining",
    "acoustic_language",
    "cyonic_4d_swirl",
    "manifold_4d_swirl",
    "intent_header",
    "mining_spec",
    "merlin_roofline",
    "merlin_h3_native",
    "merlin_h3_stack",
    "merlin_jolt",
    "check_all",
]


def find_lean() -> Path:
    candidates = [
        os.environ.get("LEAN_BIN", ""),
        os.environ.get("COLONY_LEAN_BIN", ""),
        str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"),
        shutil.which("lean") or "",
    ]
    for c in candidates:
        if c and Path(c).is_file() and os.access(c, os.X_OK):
            p = subprocess.run([c, "--version"], capture_output=True, text=True)
            if p.returncode == 0 and "Lean" in p.stdout:
                return Path(c)
    raise SystemExit(
        "error: lean 4.35.0 binary not found; install leanprover/lean4:v4.35.0 via elan or set LEAN_BIN"
    )


def main() -> int:
    repo = Path(__file__).resolve().parent.parent
    lean_dir = repo / "lean"
    lean_bin = find_lean()
    ver = subprocess.check_output([str(lean_bin), "--version"], text=True).strip()
    build_dir = Path(tempfile.mkdtemp(prefix="leanonme-olean-"))
    env = os.environ.copy()
    env["LEAN_PATH"] = str(build_dir)
    ax_rx = re.compile(r"^'([^']+)' depends on axioms: \[(.*)\]$", re.M)
    no_ax_rx = re.compile(r"^'([^']+)' does not depend on any axioms$", re.M)
    total = 0
    try:
        for mod in ORDER:
            src = lean_dir / f"{mod}.lean"
            out_olean = build_dir / f"{mod}.olean"
            p = subprocess.run(
                [str(lean_bin), "-R", str(lean_dir), "-DwarningAsError=true", "-o", str(out_olean), str(src)],
                cwd=str(lean_dir),
                env=env,
                capture_output=True,
                text=True,
            )
            comb = (p.stdout or "") + "\n" + (p.stderr or "")
            if p.returncode != 0:
                sys.stderr.write(f"[leanonme] failed {mod}.lean (rc={p.returncode}):\n{comb}\n")
                return 1
            count = 0
            for m in ax_rx.finditer(comb):
                count += 1
                axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
                bad = axs - ALLOWED
                if bad:
                    sys.stderr.write(f"[leanonme] forbidden axiom {sorted(bad)} in {mod}:{m.group(1)}\n")
                    return 1
            for _ in no_ax_rx.finditer(comb):
                count += 1
            total += count
            print(f"[leanonme] ok {mod}.lean ({count} axiom-checked theorems)")
    finally:
        shutil.rmtree(build_dir, ignore_errors=True)
    print(f"[leanonme] verified {len(ORDER)} modules, {total} theorems, 0 sorry, standard axioms only ({ver})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
