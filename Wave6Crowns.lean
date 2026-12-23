-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Wave6Crowns.FpCore
import Wave6Crowns.FpKernelDuality
import Wave6Crowns.HigherOrderU3Alpha8Variety
import Wave6Crowns.NaturalDensityBarrierAndFekete
import Wave6Crowns.AdditiveFlagAlgebraPSD
import Wave6Crowns.RosaMixedVdWAndCameronErdos
import Wave6Crowns.KorskyHarmonicZhiEnergyAndRudin
import Wave6Crowns.NonVacuityAndControls

/-!
# `Wave6Crowns` — Root Aggregator for Wave-6 Sovereign Suite (`0TH-2026-098`, `R311–R315`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-custom-axiom Lean 4.36.0 formalization
spanning five zero-overlap breakthroughs around Erdős Problem #142:

- **Pillar 1 (`R311`):** `Wave6Crowns.FpKernelDuality` + `Wave6Crowns.HigherOrderU3Alpha8Variety`
  — All-`(k, n)` finite-field kernel duality (`fp_kernel_duality`), four-class Hankel spectrum,
  and simultaneous all-5-pattern `α^8` suppression on the `U^3`-uniform quartic-norm variety `B_5(p, m)`.
- **Pillar 2 (`R312`):** `Wave6Crowns.NaturalDensityBarrierAndFekete`
  — Simultaneous Fekete + carry-free Behrend oscillation barrier (`kelley_meka_vs_behrend_oscillator`)
  and unamortized density-increment rank-loss barrier (`behrend_exponent_requires_amortization`).
- **Pillar 3 (`R313`):** `Wave6Crowns.AdditiveFlagAlgebraPSD`
  — Zero-Mathlib Additive Flag Algebra PSD engine, exact Goodman 3-AP & Schur identities,
  interval `[1..11]` Schur counterexample, and 5 pair-weighted Flag Algebra supersaturation & cap theorems.
- **Pillar 4 (`R314`):** `Wave6Crowns.RosaMixedVdWAndCameronErdos`
  — Exact all-prime Rosa threshold `W(p) = p(p - 1) + 1`, universal `W(p + 1) ≥ p^2 + 3`,
  cumulative-drift multi-residue cost `2 P^+(H) + 2g ≥ m`, pure-kernel exact `W(4)=12, W(6)=28`,
  and Cameron–Erdős counting-to-dyadic-regularity bridge.
- **Pillar 5 (`R315`):** `Wave6Crowns.KorskyHarmonicZhiEnergyAndRudin`
  — Korsky harmonic-triple reciprocal duality & complete parametrization (`h_harm(5..18)`),
  Yao Zhi all-exponent cleared-power Hölder energy interpolation & persistent-subset BSG,
  and Cushman–Glidewell Rudin squares-in-AP (`24 ∣ d` & infinite `√(8/3) √N` family).
-/
