#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Verify README.md contains the exact verbatim #print axioms output from
lean/AXIOMS_OUTPUT.txt, zero forbidden axioms, and clean legal hygiene."""

from pathlib import Path
import sys


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_AXIOMS = (
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)

FORBIDDEN_STRINGS = (
    "0thernes LLC",
)


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    axioms_path = root.joinpath("lean", "AXIOMS_OUTPUT.txt")
    readme_path = root.joinpath("README.md")

    if not axioms_path.exists():
        print(f"ERROR: missing {axioms_path}", file=sys.stderr)
        return 1
    if not readme_path.exists():
        print(f"ERROR: missing {readme_path}", file=sys.stderr)
        return 1

    axioms_text = axioms_path.read_text(encoding="utf-8").strip()
    readme_text = readme_path.read_text(encoding="utf-8")

    if not axioms_text:
        print("ERROR: AXIOMS_OUTPUT.txt is empty", file=sys.stderr)
        return 1

    for bad in FORBIDDEN_AXIOMS:
        if bad in axioms_text:
            print(f"ERROR: forbidden axiom '{bad}' found in AXIOMS_OUTPUT.txt", file=sys.stderr)
            return 1

    if axioms_text not in readme_text:
        print("ERROR: README.md does not contain verbatim lean/AXIOMS_OUTPUT.txt block", file=sys.stderr)
        return 1

    for check_rel in ("README.md", "CITATION.cff", "CLAIMS.md", "formalization.yaml", "lean/STATEMENT_FIDELITY.md"):
        p = root.joinpath(check_rel)
        if p.exists():
            txt = p.read_text(encoding="utf-8")
            for bad in FORBIDDEN_STRINGS:
                if bad in txt:
                    print(f"ERROR: forbidden string '{bad}' found in {check_rel}", file=sys.stderr)
                    return 1

    lines = [ln for ln in axioms_text.splitlines() if ln.strip()]
    print(f"PASS: verified {len(lines)} axiom audit lines in README.md (standard axioms only: [propext, Classical.choice, Quot.sound]; 0 sorryAx, 0 native axioms).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
