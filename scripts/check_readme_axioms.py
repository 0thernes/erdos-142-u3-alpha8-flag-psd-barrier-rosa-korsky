#!/usr/bin/env python3
"""Verify README.md axiom claims match audit_artifacts/verify_axioms_output.txt."""

import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    audit_path = root / "audit_artifacts" / "verify_axioms_output.txt"
    readme_path = root / "README.md"
    if not audit_path.exists():
        print(f"Missing {audit_path}", file=sys.stderr)
        return 1
    text = audit_path.read_text(encoding="utf-8-sig")
    pattern = re.compile(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
        re.S,
    )
    matches = pattern.findall(text)
    if not matches:
        print("No axiom audit lines found!", file=sys.stderr)
        return 1
    used = set()
    zero_axiom_count = 0
    choice_free_count = 0
    for thm, ax_str in matches:
        if not ax_str.strip():
            zero_axiom_count += 1
            choice_free_count += 1
            continue
        axs = [a.strip() for a in ax_str.split(",") if a.strip()]
        for a in axs:
            if a not in ALLOWED:
                print(f"DISALLOWED AXIOM '{a}' in theorem '{thm}'!", file=sys.stderr)
                return 1
            used.add(a)
        if "Classical.choice" not in axs:
            choice_free_count += 1
    print(
        f"[PASS] Audited {len(matches)} declarations "
        f"({zero_axiom_count} zero-axiom, {choice_free_count} choice-free); "
        f"axioms strictly within {sorted(used)}"
    )
    if readme_path.exists():
        readme = readme_path.read_text(encoding="utf-8")
        if "Classical.choice" in used and "all theorems are choice-free" in readme.lower():
            print("README falsely claims all theorems are choice-free!", file=sys.stderr)
            return 1
        if str(len(matches)) not in readme:
            print(
                f"README does not report exact audited count {len(matches)}!",
                file=sys.stderr,
            )
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
