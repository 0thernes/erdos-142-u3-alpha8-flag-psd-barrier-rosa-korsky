# Wave-6 Sovereign Additive Combinatorics Suite (`0TH-2026-098`, `R317–R321`)

**Simultaneous All-5-Pattern $\alpha^8$ Anisotropic Varieties, Natural-Density Barriers, Exact-Integer Additive Flag-Algebra PSD Duals, Mixed Van der Waerden / Cameron–Erdős Structure, and Korsky–Zhi–Rudin Theorems in Zero-Mathlib Lean 4.36.0**

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington, USA`)
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Repository:** `https://github.com/0thernes/erdos-142-u3-alpha8-flag-psd-barrier-rosa-korsky`
- **Archive Entry:** `0TH-2026-098` · Results **`R317–R321`**
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, `autoImplicit = false`, `warningAsError = true`)
- **Epistemic Status:** **Not peer reviewed.** **Erdős Problem #142** (\$10,000) remains **OPEN** worldwide (`0 / 1,900` grand open problems retired).

---

## Verification Summary (Zero `sorry`, Zero `native_decide`, Zero Custom Axioms)

| Verification Layer | Result | Evidence |
|---|---|---|
| **Lean 4.36.0 Build** | **PASS (29 jobs, 0 warnings)** | `12` `.lean` files, `10,256` LOC, `autoImplicit = false`, `warningAsError = true`, `0` `maxHeartbeats`/`maxRecDepth` overrides |
| **Axiom Audit (`VerifyAxioms.lean`)** | **PASS (`94` audited declarations)** | `4` zero-axiom (`[]`), `4` `[propext]`, `13` `[propext, Quot.sound]` (**`21` choice-free**), `73` `[propext, Classical.choice, Quot.sound]` — strictly within standard Lean axioms (`audit_artifacts/verify_axioms_output.txt`) |
| **Independent Kernel Replay** | **PASS (exit 0)** | `lake env leanchecker --fresh Wave6Crowns` and `lake env leanchecker --fresh Solution` |
| **Live Negative Lean Tamper Test** | **PASS (rejected, exit 1)** | `theorem bad : 2 + 2 = 5 := by decide` rejected by active Lean 4.36.0 kernel |
| **Exact-Integer Python Oracle** | **PASS + 5/5 tamper tests caught** | `scripts/verify_wave6.py --tamper-test` (AST-audited: `0` `ast.Div`, `0` `float`) |
| **Monograph PDF & arXiv Tarball** | **PASS (0 warnings, 9 pages)** | `dist/Donahue_2026_erdos142_u3_alpha8_flag_psd_barrier_rosa_korsky.pdf` (`176,050` bytes, SHA-256 `3d2a78aab50ce5f33794a6c0a6927925350ba92a9269bdc5fe1d4e72e5a5d8b1`); clean-room verified `dist/arxiv_submission.tar.gz` (`15,015` bytes, SHA-256 `f5e160e8052753453fc740d5304552920d79b91f3bbc74ffb34917b19649d24b`) |
| **Cryptographic Timestamp** | **PASS** | `CHECKSUMS.sha256` + DigiCert RFC 3161 TSA `CHECKSUMS.sha256.tsr` |

---

## Five Zero-Overlap Machine-Checked Pillars (`R317–R321`)

1. **Pillar 1 (`R317`) — Universal $\mathbb{F}_p$ Kernel Duality & Simultaneous All-5-Pattern $\alpha^8$ Anisotropic Variety $B_5(p, m)$**
   - Modules: `Wave6Crowns/FpCore.lean` (`758` LOC), `Wave6Crowns/FpKernelDuality.lean` (`765` LOC), `Wave6Crowns/HigherOrderU3Alpha8Variety.lean` (`2,808` LOC).
   - Proves universal all-$(k,n)$ finite-field Gaussian-elimination kernel duality $p^k |\ker M| = p^n |\ker M^T|$ (`fp_kernel_duality`), exact four-class Hankel bilinear slice spectrum (`p^2(2p-1)`, `3p^2-2p`, `≤ (2p-1)^2`, `p^4`), **simultaneous all-5-pattern $\alpha^8$ suppression** on $B_5(p, m) \subset \mathbb{F}_p^{3m+4}$ ($p^8 \#\Lambda(B_5) \le 4 |G|^2$ whenever $(p^3 - 1)(2p - 1)^m \le p^{2m}$, three full powers below random $\alpha^5$), direct-product scaling to arbitrarily small $\alpha = p^{-t}$, and brute-force pure-kernel certification at $B_5(5, 1)$ (`|B_5(5,1)| = 10,045`, `#5AP = 11,785`, `165.73×` below random `5^9 = 1,953,125`, permanent cofactor count `489`).
   - *Prior attribution:* Self-contained prerequisites ($N_4$ anisotropy for $p \equiv 1 \pmod 4$ and the $5p^3 - 6p^2 + 3p - 1$ permanent $U^3$ cofactor law, values `89, 489, 1441`) were first formalized in prior repository `0TH-2026-092` (`R281`); all-5-pattern $\alpha^8$ suppression, Hankel slice classification, universal $\mathbb{F}_p$ kernel duality, and $B_5(5,1)$ certification are strictly new here.

2. **Pillar 2 (`R318`) — Natural-Density Barriers: Fekete–Behrend–Kelley–Meka Oscillator & Unamortized Rank-Loss Obstruction**
   - Module: `Wave6Crowns/NaturalDensityBarrierAndFekete.lean` (`1,013` LOC).
   - Proves exact Fekete subadditivity, monotonicity, 1-Lipschitz, and 16-supermultiplicativity of dyadic ceiling envelopes; constructs the **simultaneous Fekete–Behrend–Kelley–Meka oscillator** ($\forall b \ge 3$, instantiated at $b = 12$) separating Behrend $\exp(-c\sqrt{\log N})$ from Kelley–Meka $\exp(-c(\log N)^{1/12})$; and proves the choice-free (`[propext, Quot.sound]`) **unamortized increment rank-loss barrier** forcing $a + b \le 2$ to reach Behrend's exponent $1/2$.

3. **Pillar 3 (`R319`) — Exact-Integer Additive Flag-Algebra PSD Engine & Pair-Weighted Supersaturation Duals**
   - Module: `Wave6Crowns/AdditiveFlagAlgebraPSD.lean` (`1,452` LOC).
   - Proves exact-integer PSD sum-of-squares bounds over arbitrary `FinAbGroup N`, Goodman monochromatic 3-AP & Schur group identities, the **0-axiom** interval-$[1..11]$ Schur violation ($8/55 < 1/4$), and **seven pair-weighted flag-algebra supersaturation & sharp universal cap duals** at $m = 5$ and $m = 8$.

4. **Pillar 4 (`R320`) — Rosa Mixed Van der Waerden Thresholds, Universal Drift Cost & Cameron–Erdős Hereditary Counting**
   - Module: `Wave6Crowns/RosaMixedVdWAndCameronErdos.lean` (`1,626` LOC).
   - Proves the hitting-set/$r_k$ equivalence, the **universal cumulative drift-cost inequality** $m \le 2\operatorname{posDrift}_p(S) + 2g$ for ALL $m \ge 1$, the **exact prime classification** $W(p) = p(p-1)+1$ ($\forall$ prime $p$), $W(p+1) \ge p^2 + 3$ ($\forall$ odd prime $p \ge 3$), pure-kernel exact composites $W(4) = 12$ and $W(6) = 28$ (`W(2..7,11) = 3,7,12,21,28,43,111`, `W(8) ≥ 52`, `W(12) ≥ 124`), plus the Cameron–Erdős hereditary lower bound, submultiplicativity, block regularity bridge, and exact pure-kernel counts $F_3(1..8) = 2, 4, 7, 13, 23, 40, 65, 106$ (`106 < 13^2 = 169`).

5. **Pillar 5 (`R321`) — Korsky Harmonic Reciprocals, Zhi Cleared Hölder Energy Interpolation, Persistent BSG & Rudin $\sqrt{8/3}$**
   - Module: `Wave6Crowns/KorskyHarmonicZhiEnergyAndRudin.lean` (`1,343` LOC).
   - Proves Korsky divisor-reciprocal duality, complete parametrization, infinite near-1 family, prohibitions on three powers of 2 and three primes, quantitative $r_3$ transfer, and pure-kernel exact $h_{\mathrm{harm}}(5, 6, 10, 12, 15, 18) = (5, 5, 9, 11, 13, 15)$; Zhi log-convexity & cleared Hölder interpolation $E_{a+u}^{u+v} \le E_a^v E_{a+u+v}^u$, popular-sum sifting, persistent BSG hereditary core + $\mathbb{Z}/17\mathbb{Z}$ witness; and Rudin's $24 \mid (y^2 - x^2)$, universal $\sqrt{8/3}$ lower-bound square progression ($2M$ squares in $1+24i$ of length $M(3M-1)/2 + 1$), and 0-axiom finite witnesses (`3/3, 4/5, 5/8, 7/16, 8/23`).

6. **Controls, Specification Targets & Audits**
   - `Wave6Crowns/NonVacuityAndControls.lean` (`148` LOC, 8 positive/negative controls), `Challenge.lean` (`112` LOC, 15 decoupled targets), `Solution.lean` (`73` LOC, 15 zero-`sorry` proofs), `VerifyAxioms.lean` (`123` LOC, 94 `#print axioms` checks).

---

## Quick Verification

```bash
lake build Wave6Crowns Challenge Solution VerifyAxioms
lake env lean VerifyAxioms.lean > /tmp/verify_axioms.txt
diff -u --strip-trailing-cr audit_artifacts/verify_axioms_output.txt /tmp/verify_axioms.txt
python3 scripts/check_readme_axioms.py
lake env leanchecker --fresh Wave6Crowns
lake env leanchecker --fresh Solution
python3 scripts/verify_wave6.py --tamper-test
sha256sum -c CHECKSUMS.sha256
```

See [CLAIMS.md](CLAIMS.md), [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md), [LIMITATIONS.md](LIMITATIONS.md), and [REPLICATION.md](REPLICATION.md) for the full audited ledger, fidelity map, honest limitations, and replication guide.

---

## License & Disclosure

- **Code (`Wave6Crowns/`, `*.lean`, `scripts/`, `.github/`):** Apache License 2.0 ([LICENSE](LICENSE)).
- **Manuscripts & Documentation (`paper/`, `dist/`, `*.md`):** CC-BY-4.0 ([LICENSE-DOCS](LICENSE-DOCS)).
- **AI-Assistance Disclosure:** AI-assisted formalization and LaTeX drafting tools were used under the direction, verification, and editorial responsibility of Alexander Stephen Donahue. Every mathematical claim rests strictly on Lean 4.36.0 kernel verification and independent exact-integer recomputation.
