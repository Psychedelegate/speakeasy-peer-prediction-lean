# speakeasy-peer-prediction-lean

Machine-checked Lean 4 formalization and extension of:

> **Fang-Yi Yu and Yuang Zhang**, *"Speakeasy: Auditing Cheap Signals in Peer Prediction"*,
> 40th Conference on Neural Information Processing Systems (**NeurIPS 2026**), `arXiv:2612.31719v1` [cs.GT], December 18, 2026.

All **139 public theorems and lemmas** across 5 modules compile with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`; verified in `axioms.txt`).

---

## Module Overview

| Module | Theorems / Lemmas | Paper Results & Extensions Covered |
|---|---:|---|
| `Speakeasy/Core.lean` | 53 | Finite source model, symmetric PSD `ScoreMatrix d` inequalities (`diag_nonneg`, `pair_psd_ineq`, `cauchy_schwarz`, `jensen_audit`), **Definitions 3.1–3.2**, **Eqs. (2)–(4)**, **Lemma 3.3** (all 4 parts + quantitative IC & welfare gaps), **Corollary 3.5** (no-audit baseline) |
| `Speakeasy/OptimalAudit.lean` | 33 | Compactness of `Δ_C`, continuity of tolerances, **Theorem 3.4** (optimal/worst-case audit existence, 3 cost regimes, LP equivalence & optimality), **Proposition 3.6** (`4 ‖S - S'‖_∞` Lipschitz stability, `8 ‖S - S̄‖_∞` plug-in suboptimality, exact sample-size threshold algebra) |
| `Speakeasy/LearningDynamics.lean` | 30 | **Lemma B.1** (exact potential `Φ_λ`), **Theorem 3.7** (log-linear learning transition kernel, detailed balance, stationarity, sharper `((d+1)² - 1)` stationary lower bound + rational form, Cesàro geometric-mixing bound, necessity `δ_Φ > 0 → λ < λ_ic(r)`), **Lemma 3.8** |
| `Speakeasy/Mechanisms.lean` | 10 | **Theorem 4.3** (general strategies under source independence), **Assumption 4.4 & Theorem 4.5** (lazy strategies under `ε`-uniform contraction, with repaired nonnegativity hypotheses), **Lemma E.1** (CA mixing contraction), **Appendix E.4** (DMI multiplicative contraction) |
| `Speakeasy/Extensions.lean` | 13 | Novel exact potential-dominance characterization `λ_pot(r)`, **Strong-Truthfulness / Learning-Dynamics Paradox witness**, PSD welfare upper bound, convex-hull audit impossibility, strict audit advantage, **Proposition 3.6 constant-4 sharpness witness**, and **Theorem 4.5 omitted-nonnegativity counterexample** |
| **Total** | **139** | **100% verified on standard axioms only** |

---

## Direct-PDF Audit Catches & Repairs

1. **Omitted nonnegativity hypotheses in Theorem 4.5 (`audit_theorem_4_5_eq18_eq19_fails_without_nonneg`):**
   The statement of Theorem 4.5 assumes only that `S` is informed truthful with a PSD expected score matrix and is an `ε`-uniform contraction, omitting the standing nonnegativity assumptions `S(i, r) ≥ 0` and `λ ≥ 0` from Section 2. Both are strictly required for the proof step Eq. (18) ≤ Eq. (19). We exhibit the explicit strictly positive-definite matrix `S = [[2, -1], [-1, 1]]` (`negOffDiagMatrix`) with `r = e_1`, `ρ = e_0`, `ζ = 0`, `λ = 0`, where Eq. (18) evaluates to `1` while Eq. (19) evaluates to `0`. Our formalized `theorem_4_5_lazy_welfare` supplies `∀ i, 0 ≤ auditScore S i r` and `0 ≤ lam` explicitly.
2. **Sharper stationary lower bound in Theorem 3.7 (`theorem_3_7_stationary_lower_bound_rational`, `theorem_3_7_stationary_lower_bound_sharp`):**
   Eq. (10) bounds the number of non-truthful profiles by `(d + 1)²`; the exact cardinality is `(d + 1)² - 1`, yielding the tighter rational bound `π_β(0, 0) ≥ 1 / (1 + ((d + 1)² - 1) exp(-β δ_Φ)) ≥ 1 - ((d + 1)² - 1) exp(-β δ_Φ)`, from which the paper's bound follows as an immediate corollary.

---

## Novel Extensions

1. **Exact Potential-Dominance Threshold `λ_pot(r)` & Strong-Truthfulness / Learning-Dynamics Paradox:**
   - **`theorem_potential_dominance_iff`:** For any symmetric PSD `S` and audit `r`,
     `δ_Φ > 0 ↔ λ < λ_pot(r) := min(λ_ic(r), min_{k ∈ C} [λ_wel^k(r) + (S(k, k) - S(0, 0)) / 2])`.
   - **`corollary_lambdaST_le_lambdaPot_of_diag`:** Immediately recovers and sharpens Lemma 3.8 whenever `S(k, k) ≥ S(0, 0)`.
   - **`theorem_lambdaPot_lipschitz`:** Proves `|λ_pot(r; S) - λ_pot(r; S')| ≤ 4 ‖S - S'‖_∞`.
   - **Paradox Witness (`paradox_strongly_truthful`, `paradox_potentialGap_neg`, `paradox_stationary_favors_cheap`):** For `S = diag(2, 1)` (truthful source strictly more self-consistent than cheap source) at `λ = 7/4 < 2 = λ_st`, truth-telling is **strongly truthful**, yet `δ_Φ ≤ -1/2 < 0` and `π_β(1, 1) / π_β(0, 0) = exp(β / 2) > 1` for all `β > 0` — so log-linear learning converges to the cheap-signal equilibrium despite strong truthfulness.
2. **Geometric Audit Bounds, Convex-Hull Impossibility, & Strict Audit Advantage:**
   - **`theorem_welfare_tolerance_upper_bound`:** `λ_wel(r) ≤ S(0, 0) - S(0, r)` for every `r ∈ Δ_C`.
   - **`theorem_convex_hull_audit_impossibility`:** If `S(0, ·) = S(r_0, ·)` for some `r_0 ∈ Δ_C`, then `λ_ic(r) ≤ 0` and `λ_wel(r) ≤ 0` for *every* audit `r`.
   - **`theorem_strict_audit_advantage`:** Quantitative gain `λ*_st ≥ λ_st^base + γ` whenever `S(k, r) - S(0, r) ≥ γ` for all `k ∈ C`.
3. **Exact Sharpness of Proposition 3.6's Constant 4 (`theorem_prop_3_6_constant_4_sharp`):**
   - Nonnegative symmetric PSD witness `S = [[9, 3], [3, 1]]`, `S' = [[10, 2], [2, 2]]` attaining `|λ_st(r; S) - λ_st(r; S')| = 4 ‖S - S'‖_∞` with exact equality.

---

## Scope & Limitations

- **Statistical concentration / Markov spectral gap:** In Proposition 3.6, we formalize the complete deterministic perturbation chain (`4 ‖S - S'‖_∞`, `8 ‖S - S̄‖_∞`, and the exact sample-size threshold algebra) rather than re-proving Hoeffding's inequality and the union bound. In Theorem 3.7, we formalize the full exact potential, detailed balance, stationarity, sharper Gibbs concentration, and Cesàro geometric-mixing bound taking the standard reversible-chain spectral-gap inequality (Levin–Peres Theorem 12.3, Eq. 11) as hypothesis.
- **Section 4 probability space:** Theorems 4.3 and 4.5 are formalized via the exact conditional-expectation / contraction-vector decompositions used in Appendix C rather than constructing an ambient probability measure space over `Ω`.
- **Empirical benchmarks (Section 5):** The ICLR peer-review and HANS experimental evaluations are outside the scope of a mathematical formalization.

---

## Building & Verifying

```bash
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

Toolchain: `leanprover/lean4:v4.37.0-rc2` with Mathlib pinned in `lake-manifest.json`.
