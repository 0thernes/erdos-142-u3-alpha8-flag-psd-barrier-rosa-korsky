# Independent Replication Guide (`0TH-2026-098`)

All results in this repository compile from scratch with **zero Mathlib** and **zero external Python packages** (Python 3 standard library only).

## 1. Prerequisites

- [elan](https://github.com/leanprover/elan) (automatically installs pinned `leanprover/lean4:v4.36.0` from `lean-toolchain`)
- Python `>= 3.10`
- Optional (for regenerating the monograph PDF): [Tectonic](https://tectonic-typesetting.github.io/)

## 2. Full Lean 4.36.0 Verification & Axiom Replay

```bash
git clone https://github.com/0thernes/erdos-142-u3-alpha8-flag-psd-barrier-rosa-korsky.git
cd erdos-142-u3-alpha8-flag-psd-barrier-rosa-korsky

# 1. Build all modules (strict: autoImplicit = false, warningAsError = true)
lake build Wave6Crowns Challenge Solution VerifyAxioms

# 2. Replay all 94 #print axioms statements and verify zero drift
lake env lean VerifyAxioms.lean > /tmp/verify_axioms_replay.txt
diff -u --strip-trailing-cr audit_artifacts/verify_axioms_output.txt /tmp/verify_axioms_replay.txt
python3 scripts/check_readme_axioms.py

# 3. Independent fresh kernel replay via leanchecker
lake env leanchecker --fresh Wave6Crowns
lake env leanchecker --fresh Solution

# 4. Live negative tamper test (kernel MUST reject false theorem)
printf 'theorem tamper_false : (2 : Nat) + 2 = 5 := by decide\n' > /tmp/tamper_test.lean
! lake env lean /tmp/tamper_test.lean
```

## 3. Independent Exact-Integer Python Oracle & Tamper Tests

```bash
python3 scripts/verify_wave6.py --tamper-test
```

This runs an AST purity audit (confirming `0` `ast.Div` nodes and `0` `float` references), recomputes every finite table and algebraic identity across Pillars 1–5 in exact arbitrary-precision integers, and runs 5 synthetic corruption tamper checks confirming each fails cleanly.

## 4. Cryptographic Manifest & Monograph Rebuild

```bash
# Verify SHA-256 manifest
sha256sum -c CHECKSUMS.sha256

# Optional: rebuild monograph from paper/main.tex with Tectonic
tectonic -X compile paper/main.tex --outdir paper/build
```
