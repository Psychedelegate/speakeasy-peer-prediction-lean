import Speakeasy.Core
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Speakeasy: General Mechanisms, Inheriting Truthfulness, and Contraction Lemmas

Formalizes Section 4, Appendix C, and Appendix E of
Fang-Yi Yu and Yuang Zhang, *"Speakeasy: Auditing Cheap Signals in Peer Prediction"*
(NeurIPS 2026, arXiv:2612.31719v1, Dec 2026):

- **Definition 4.1–4.2 & Theorem 4.3**: Truthfulness of the Speakeasy mechanism `S_r` against
  the general strategy class under source independence and informed truthfulness of `S`.
- **Assumption 4.4 & Theorem 4.5**: Approximate informed truthfulness (`2ε` IC, `6ε` welfare)
  against the lazy strategy class under `ε`-uniform contraction — explicitly documenting and
  supplying the standing nonnegativity hypotheses `S ≥ 0` and `λ ≥ 0` omitted from the paper's
  theorem statement (see `Speakeasy/Extensions.lean` for the counterexample when `S ≥ 0` is dropped).
- **Lemma E.1**: Exact uniform contraction `S_CA(f(x), y) = (1 - α) S_CA(x, y)` of the Correlated
  Agreement (CA) mechanism under mixing manipulations.
- **DMI Contraction (Appendix E.4)**: Exact multiplicative contraction
  `S_DMI(T(x), y) = |det T| · S_DMI(x, y)` under arbitrary stochastic channels `T`.
-/

open Finset BigOperators

namespace Speakeasy

/-! ## 1. Theorem 4.3: General Strategies Under Source Independence -/

/-- Decomposition of Alice's expected payoff against a truthful peer `τ_B` for a general
strategy `σ_A` under source independence (Section 4.2, Appendix C):
- `c ∈ [0, 1]` is `Pr[0 ∈ Q]`,
- `ePlus = E[S(x̂, y_0) | 0 ∈ Q]`, `eMinus = E[S(x̂, y_0) | 0 ∉ Q]`,
- `aPlus k = E[S(x̂, z_k) | 0 ∈ Q]`, `aMinus k = E[S(x̂, z_k) | 0 ∉ Q]`. -/
structure GeneralDeviation (d : ℕ) (baseTruthScore : ℝ) where
  c : ℝ
  hc0 : 0 ≤ c
  hc1 : c ≤ 1
  ePlus : ℝ
  eMinus : ℝ
  aPlus : Fin d → ℝ
  aMinus : Fin d → ℝ
  /-- Informed truthfulness clause (i) + source independence (Eq. 12). -/
  hePlus_le : ePlus ≤ baseTruthScore
  /-- Informed truthfulness clause (iii) + source independence. -/
  heMinus_eq : eMinus = 0
  /-- Standing nonnegativity of expected scores (Eq. 13). -/
  haPlus_nn : ∀ k, 0 ≤ aPlus k
  haMinus_nn : ∀ k, 0 ≤ aMinus k

/-- Expected payoff `U_A^λ(σ_A, τ_B; r)` of a general strategy against a truthful peer. -/
def generalPayoffA {d : ℕ} {E0 : ℝ} (dev : GeneralDeviation d E0) (lam : ℝ)
    (r : Fin d → ℝ) : ℝ :=
  dev.c * (dev.ePlus - ∑ k : Fin d, r k * dev.aPlus k - lam) +
  (1 - dev.c) * (dev.eMinus - ∑ k : Fin d, r k * dev.aMinus k)

/-- **Theorem 4.3 (Weak Bound):** Under source independence and informed truthfulness of `S`,
for any `r ∈ Δ_C` and `λ < E[S(x_0, y_0)]`, no general strategy beats truth-telling `E_0 - λ`. -/
theorem theorem_4_3_general_payoff_le {d : ℕ} {E0 lam : ℝ}
    (dev : GeneralDeviation d E0) {r : Fin d → ℝ} (hr : IsSimplex r)
    (hlam : lam < E0) :
    generalPayoffA dev lam r ≤ E0 - lam := by
  unfold generalPayoffA
  have haPlus : 0 ≤ ∑ k : Fin d, r k * dev.aPlus k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hr.1 k) (dev.haPlus_nn k)
  have haMinus : 0 ≤ ∑ k : Fin d, r k * dev.aMinus k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hr.1 k) (dev.haMinus_nn k)
  have h1 : dev.ePlus - ∑ k : Fin d, r k * dev.aPlus k - lam ≤ E0 - lam := by
    linarith [dev.hePlus_le]
  have h2 : dev.eMinus - ∑ k : Fin d, r k * dev.aMinus k ≤ 0 := by
    rw [dev.heMinus_eq]; linarith
  have hterm1 : dev.c * (dev.ePlus - ∑ k : Fin d, r k * dev.aPlus k - lam) ≤ dev.c * (E0 - lam) :=
    mul_le_mul_of_nonneg_left h1 dev.hc0
  have hterm2 : (1 - dev.c) * (dev.eMinus - ∑ k : Fin d, r k * dev.aMinus k) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [dev.hc1]) h2
  nlinarith [dev.hc1]

/-- **Theorem 4.3 (Strict BNE):** Every non-truthful general strategy (either `c < 1` or
strictly suboptimal conditional score `ePlus < E_0`) earns strictly less than truth-telling. -/
theorem theorem_4_3_general_strict_bne {d : ℕ} {E0 lam : ℝ}
    (dev : GeneralDeviation d E0) {r : Fin d → ℝ} (hr : IsSimplex r)
    (hlam : lam < E0) (hnonTruth : dev.c < 1 ∨ dev.ePlus < E0) :
    generalPayoffA dev lam r < E0 - lam := by
  unfold generalPayoffA
  have haPlus : 0 ≤ ∑ k : Fin d, r k * dev.aPlus k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hr.1 k) (dev.haPlus_nn k)
  have haMinus : 0 ≤ ∑ k : Fin d, r k * dev.aMinus k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hr.1 k) (dev.haMinus_nn k)
  have h2 : dev.eMinus - ∑ k : Fin d, r k * dev.aMinus k ≤ 0 := by
    rw [dev.heMinus_eq]; linarith
  have hterm2 : (1 - dev.c) * (dev.eMinus - ∑ k : Fin d, r k * dev.aMinus k) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [dev.hc1]) h2
  rcases hnonTruth with hc | he
  · have hterm1 : dev.c * (dev.ePlus - ∑ k : Fin d, r k * dev.aPlus k - lam) ≤ dev.c * (E0 - lam) :=
      mul_le_mul_of_nonneg_left (by linarith [dev.hePlus_le]) dev.hc0
    nlinarith
  · by_cases hc0 : dev.c = 0
    · rw [hc0, zero_mul, zero_add]; linarith
    · have hcpos : 0 < dev.c := lt_of_le_of_ne dev.hc0 (Ne.symm hc0)
      have hterm1 : dev.c * (dev.ePlus - ∑ k : Fin d, r k * dev.aPlus k - lam) <
          dev.c * (E0 - lam) :=
        mul_lt_mul_of_pos_left (by linarith) hcpos
      nlinarith [dev.hc1]

/-! ## 2. Assumption 4.4 & Theorem 4.5: Lazy Strategies Under `ε`-Uniform Contraction -/

/-- A lazy strategy `σ = (p, (f_i))` represented by its source mixture `p ∈ Δ_M`
and per-source contraction factors `η_i ∈ [0, 1]` from Assumption 4.4. -/
structure LazyStrategy (d : ℕ) where
  p : Fin (d + 1) → ℝ
  hp : IsSimplex p
  η : Fin (d + 1) → ℝ
  hη0 : ∀ i, 0 ≤ η i
  hη1 : ∀ i, η i ≤ 1

/-- Contraction-weighted vector `ρ_i := η_i p_i`. -/
def contractionVec {d : ℕ} (σ : LazyStrategy d) : Fin (d + 1) → ℝ :=
  fun i => σ.η i * σ.p i

lemma contractionVec_nonneg {d : ℕ} (σ : LazyStrategy d) (i : Fin (d + 1)) :
    0 ≤ contractionVec σ i :=
  mul_nonneg (σ.hη0 i) (σ.hp.1 i)

lemma contractionVec_le_p {d : ℕ} (σ : LazyStrategy d) (i : Fin (d + 1)) :
    contractionVec σ i ≤ σ.p i := by
  unfold contractionVec
  nlinarith [σ.hη1 i, σ.hp.1 i]

lemma contractionVec_sum_le_one {d : ℕ} (σ : LazyStrategy d) :
    ∑ i, contractionVec σ i ≤ 1 := by
  calc ∑ i, contractionVec σ i
      ≤ ∑ i, σ.p i := Finset.sum_le_sum fun i _ => contractionVec_le_p σ i
    _ = 1 := σ.hp.2

/-- Deriving Eq. (16) from per-source `ε`-uniform contraction (Assumption 4.4):
if `|E[S(f_i(x_i), g_j(y_j))] - η_i E[S(x_i, g_j(y_j))]| ≤ ε` and
`|E[S(x_i, g_j(y_j))] - ζ_j S(i, j)| ≤ ε`, then
`|∑ p_i q_j E[S(f_i(x_i), g_j(y_j))] - ρᵀ S ζ| ≤ 2 ε`. -/
theorem contraction_peer_bound {d : ℕ} (S : ScoreMatrix d) (σA σB : LazyStrategy d)
    (eFG eXG : Fin (d + 1) → Fin (d + 1) → ℝ) {ε : ℝ}
    (hA : ∀ i j, |eFG i j - σA.η i * eXG i j| ≤ ε)
    (hB : ∀ i j, |eXG i j - σB.η j * S.val i j| ≤ ε) :
    |(∑ i, ∑ j, σA.p i * σB.p j * eFG i j) -
      quadForm S (contractionVec σA) (contractionVec σB)| ≤ 2 * ε := by
  have hpair : ∀ i j, |eFG i j - σA.η i * σB.η j * S.val i j| ≤ 2 * ε := by
    intro i j
    have hsplit : eFG i j - σA.η i * σB.η j * S.val i j =
        (eFG i j - σA.η i * eXG i j) + σA.η i * (eXG i j - σB.η j * S.val i j) := by ring
    rw [hsplit]
    calc |(eFG i j - σA.η i * eXG i j) + σA.η i * (eXG i j - σB.η j * S.val i j)|
        ≤ |eFG i j - σA.η i * eXG i j| + |σA.η i * (eXG i j - σB.η j * S.val i j)| :=
          abs_add_le _ _
      _ = |eFG i j - σA.η i * eXG i j| + σA.η i * |eXG i j - σB.η j * S.val i j| := by
          rw [abs_mul, abs_of_nonneg (σA.hη0 i)]
      _ ≤ ε + 1 * ε := by
          have hmul : σA.η i * |eXG i j - σB.η j * S.val i j| ≤ 1 * ε :=
            mul_le_mul (σA.hη1 i) (hB i j) (abs_nonneg _) zero_le_one
          linarith [hA i j]
      _ = 2 * ε := by ring
  have hrew : (∑ i, ∑ j, σA.p i * σB.p j * eFG i j) -
      quadForm S (contractionVec σA) (contractionVec σB) =
      ∑ i, ∑ j, σA.p i * σB.p j * (eFG i j - σA.η i * σB.η j * S.val i j) := by
    unfold quadForm contractionVec
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  calc |∑ i, ∑ j, σA.p i * σB.p j * (eFG i j - σA.η i * σB.η j * S.val i j)|
      ≤ ∑ i, |∑ j, σA.p i * σB.p j * (eFG i j - σA.η i * σB.η j * S.val i j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |σA.p i * σB.p j * (eFG i j - σA.η i * σB.η j * S.val i j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, σA.p i * σB.p j * |eFG i j - σA.η i * σB.η j * S.val i j| := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (σA.hp.1 i) (σB.hp.1 j))]
    _ ≤ ∑ i, ∑ j, σA.p i * σB.p j * (2 * ε) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hpair i j) (mul_nonneg (σA.hp.1 i) (σB.hp.1 j))
    _ = 2 * ε := by
        have h1 : ∀ i, ∑ j, σA.p i * σB.p j * (2 * ε) = σA.p i * (2 * ε) := by
          intro i
          have : ∑ j, σA.p i * σB.p j * (2 * ε) = (∑ j, σB.p j) * (σA.p i * (2 * ε)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [this, σB.hp.2, one_mul]
        simp_rw [h1, ← Finset.sum_mul, σA.hp.2, one_mul]

/-- **Theorem 4.5 (Part 1 — Approximate IC for Lazy Strategies):**
Under `ε`-uniform contraction, `λ ≥ 0`, `r ∈ Δ_C`, and `λ < λ_st(r)`,
`U_A^λ(σ_A, τ_B; r) ≤ U_A^λ(τ_A, τ_B; r) + 2 ε`. -/
theorem theorem_4_5_lazy_ic {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (lam ε : ℝ) {r : Fin d → ℝ} (hr : IsSimplex r)
    (hlam_nn : 0 ≤ lam) (hlam : lam < lambdaST S r)
    (σA : LazyStrategy d) (expPeerTruth expAuditA : ℝ)
    (hpeer : |expPeerTruth - ∑ i, contractionVec σA i * S.val i 0| ≤ ε)
    (haudit : |expAuditA - ∑ i, contractionVec σA i * auditScore S i r| ≤ ε) :
    expPeerTruth - expAuditA - lam * σA.p 0 ≤ payoffA S lam r 0 0 + 2 * ε := by
  have h1 : expPeerTruth - expAuditA - lam * σA.p 0 ≤
      (∑ i, contractionVec σA i * S.val i 0) -
        (∑ i, contractionVec σA i * auditScore S i r) - lam * contractionVec σA 0 + 2 * ε := by
    have hp := (abs_le.mp hpeer).2
    have ha := (abs_le.mp haudit).1
    have h0 := mul_le_mul_of_nonneg_left (contractionVec_le_p σA 0) hlam_nn
    linarith
  have h2 : (∑ i, contractionVec σA i * S.val i 0) -
      (∑ i, contractionVec σA i * auditScore S i r) - lam * contractionVec σA 0 =
      ∑ i, contractionVec σA i * payoffA S lam r i 0 := by
    have hlam_sum : lam * contractionVec σA 0 =
        ∑ i : Fin (d + 1), contractionVec σA i * (if i = 0 then lam else 0) := by
      simp [mul_comm]
    rw [hlam_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold payoffA; ring
  have hpay_le : ∀ i, payoffA S lam r i 0 ≤ payoffA S lam r 0 0 := by
    intro i
    refine Fin.cases le_rfl (fun k => ?_) i
    have hdiff := payoffA_truth_sub_cheap S lam r k
    have hic : lam < lambdaIC S r := lt_of_lt_of_le hlam (min_le_left _ _)
    have hmargin := lt_of_lt_of_le hic (lambdaIC_le S r k)
    linarith
  have htruth_pos : 0 < payoffA S lam r 0 0 := by
    have hwel : lam < lambdaWel S r := lt_of_lt_of_le hlam (min_le_right _ _)
    have hw := lemma_3_3_truth_welfare_pos S lam hr hwel
    rw [mixedWelfare_truth] at hw
    unfold payoffA; simp; linarith
  have h3 : ∑ i, contractionVec σA i * payoffA S lam r i 0 ≤ payoffA S lam r 0 0 := by
    calc ∑ i, contractionVec σA i * payoffA S lam r i 0
        ≤ ∑ i, contractionVec σA i * payoffA S lam r 0 0 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hpay_le i) (contractionVec_nonneg σA i)
      _ = (∑ i, contractionVec σA i) * payoffA S lam r 0 0 := (Finset.sum_mul ..).symm
      _ ≤ 1 * payoffA S lam r 0 0 :=
          mul_le_mul_of_nonneg_right (contractionVec_sum_le_one σA) (le_of_lt htruth_pos)
      _ = payoffA S lam r 0 0 := one_mul _
  linarith

/-- **Theorem 4.5 (Part 2 — Approximate Welfare Dominance for Lazy Strategies, Repaired):**
With the standing nonnegativity hypotheses `S(i, r) ≥ 0` (implied by `S ≥ 0`) and `λ ≥ 0`
made explicit, for any `r ∈ Δ_C` with `λ < λ_st(r)`:
`W^λ(σ_A, σ_B; r) ≤ W^λ(τ_A, τ_B; r) + 6 ε`. -/
theorem theorem_4_5_lazy_welfare {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (lam ε : ℝ) {r : Fin d → ℝ} (hr : IsSimplex r)
    (hSaudit_nn : ∀ i : Fin (d + 1), 0 ≤ auditScore S i r)
    (hlam_nn : 0 ≤ lam) (hlam : lam < lambdaST S r)
    (σA σB : LazyStrategy d) (expPeerAB expPeerBA expAuditA expAuditB : ℝ)
    (hpeerAB : |expPeerAB - quadForm S (contractionVec σA) (contractionVec σB)| ≤ 2 * ε)
    (hpeerBA : |expPeerBA - quadForm S (contractionVec σB) (contractionVec σA)| ≤ 2 * ε)
    (hauditA : |expAuditA - ∑ i, contractionVec σA i * auditScore S i r| ≤ ε)
    (hauditB : |expAuditB - ∑ j, contractionVec σB j * auditScore S j r| ≤ ε) :
    (expPeerAB + expPeerBA - expAuditA - expAuditB - lam * (σA.p 0 + σB.p 0)) ≤
      pureWelfare S lam r 0 0 + 6 * ε := by
  set ρ := contractionVec σA
  set ζ := contractionVec σB
  have h1 : expPeerAB + expPeerBA - expAuditA - expAuditB - lam * (σA.p 0 + σB.p 0) ≤
      2 * quadForm S ρ ζ - (∑ i, ρ i * auditScore S i r) -
        (∑ j, ζ j * auditScore S j r) - lam * (ρ 0 + ζ 0) + 6 * ε := by
    have hAB := (abs_le.mp hpeerAB).2
    have hBA := (abs_le.mp hpeerBA).2
    rw [quadForm_symm S ζ ρ] at hBA
    have hA := (abs_le.mp hauditA).1
    have hB := (abs_le.mp hauditB).1
    have hcA := contractionVec_le_p σA 0
    have hcB := contractionVec_le_p σB 0
    have hlam_le : lam * (ρ 0 + ζ 0) ≤ lam * (σA.p 0 + σB.p 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam_nn
    linarith
  -- Eq. (19): exact expansion of ∑_{i,j} ρ_i ζ_j W^λ(e_i, e_j; r)
  have heq19 : ∑ i, ∑ j, ρ i * ζ j * pureWelfare S lam r i j =
      2 * quadForm S ρ ζ -
        (∑ j, ζ j) * (∑ i, ρ i * auditScore S i r) -
        (∑ i, ρ i) * (∑ j, ζ j * auditScore S j r) -
        lam * ((∑ j, ζ j) * ρ 0 + (∑ i, ρ i) * ζ 0) := by
    have hsplit : ∀ i j, ρ i * ζ j * pureWelfare S lam r i j =
        2 * (ρ i * S.val i j * ζ j) -
        (ρ i * auditScore S i r) * ζ j -
        ρ i * (ζ j * auditScore S j r) -
        lam * (ρ i * (if i = 0 then (1 : ℝ) else 0) * ζ j) -
        lam * (ρ i * (ζ j * (if j = 0 then (1 : ℝ) else 0))) := by
      intro i j
      unfold pureWelfare payoffA payoffB
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hA : (∑ i, ∑ j, 2 * (ρ i * S.val i j * ζ j)) = 2 * quadForm S ρ ζ := by
      unfold quadForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have hB : (∑ i, ∑ j, (ρ i * auditScore S i r) * ζ j) =
        (∑ j, ζ j) * (∑ i, ρ i * auditScore S i r) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hC : (∑ i, ∑ j, ρ i * (ζ j * auditScore S j r)) =
        (∑ i, ρ i) * (∑ j, ζ j * auditScore S j r) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hD : (∑ i, ∑ j, lam * (ρ i * (if i = 0 then (1 : ℝ) else 0) * ζ j)) =
        lam * ((∑ j, ζ j) * ρ 0) := by
      simp only [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp only [↓reduceIte, mul_one]
        ring
      · intro i _ hi
        simp only [hi, ↓reduceIte, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hE : (∑ i, ∑ j, lam * (ρ i * (ζ j * (if j = 0 then (1 : ℝ) else 0)))) =
        lam * ((∑ i, ρ i) * ζ 0) := by
      simp only [← Finset.mul_sum]
      congr 1
      have hinner : ∑ j : Fin (d + 1), ζ j * (if j = 0 then (1 : ℝ) else 0) = ζ 0 := by
        rw [Finset.sum_eq_single (0 : Fin (d + 1))]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [hinner, ← Finset.sum_mul]
    rw [hA, hB, hC, hD, hE]
    ring
  have hrho_le1 : ∑ i, ρ i ≤ 1 := contractionVec_sum_le_one σA
  have hzeta_le1 : ∑ j, ζ j ≤ 1 := contractionVec_sum_le_one σB
  have hrho_nn : ∀ i, 0 ≤ ρ i := contractionVec_nonneg σA
  have hzeta_nn : ∀ j, 0 ≤ ζ j := contractionVec_nonneg σB
  have haudA_nn : 0 ≤ ∑ i, ρ i * auditScore S i r :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hrho_nn i) (hSaudit_nn i)
  have haudB_nn : 0 ≤ ∑ j, ζ j * auditScore S j r :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hzeta_nn j) (hSaudit_nn j)
  -- Eq. (18) ≤ Eq. (19) + 6ε using S(i, r) ≥ 0 and λ ≥ 0
  have h18_19 : 2 * quadForm S ρ ζ - (∑ i, ρ i * auditScore S i r) -
      (∑ j, ζ j * auditScore S j r) - lam * (ρ 0 + ζ 0) ≤
      ∑ i, ∑ j, ρ i * ζ j * pureWelfare S lam r i j := by
    rw [heq19]
    have hA : (∑ j, ζ j) * (∑ i, ρ i * auditScore S i r) ≤ ∑ i, ρ i * auditScore S i r := by
      nlinarith
    have hB : (∑ i, ρ i) * (∑ j, ζ j * auditScore S j r) ≤ ∑ j, ζ j * auditScore S j r := by
      nlinarith
    have hC : lam * ((∑ j, ζ j) * ρ 0 + (∑ i, ρ i) * ζ 0) ≤ lam * (ρ 0 + ζ 0) := by
      apply mul_le_mul_of_nonneg_left _ hlam_nn
      nlinarith [hrho_nn 0, hzeta_nn 0]
    linarith
  have hwel : lam < lambdaWel S r := lt_of_lt_of_le hlam (min_le_right _ _)
  have hW_pos : 0 < pureWelfare S lam r 0 0 := by
    have := lemma_3_3_truth_welfare_pos S lam hr hwel
    rwa [mixedWelfare_truth, ← pureWelfare_truth] at this
  have hW_le : ∀ i j, pureWelfare S lam r i j ≤ pureWelfare S lam r 0 0 := by
    intro i j
    have hdom := (lemma_3_3_strict_welfare_iff S lam r).2 hwel
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩; exact le_rfl
    · have hne : basisVec i ≠ (e0 (d := d)) ∨ basisVec j ≠ (e0 (d := d)) := by
        by_cases hi : i = 0
        · right
          have hj : j ≠ 0 := fun h => h0 ⟨hi, h⟩
          intro heq
          have hval := congrFun heq 0
          simp [e0, basisVec] at hval; exact hj hval.symm
        · left
          intro heq
          have hval := congrFun heq 0
          simp [e0, basisVec] at hval; exact hi hval.symm
      have hlt := hdom (basisVec i) (basisVec j) (isSimplex_basisVec i) (isSimplex_basisVec j) hne
      rw [mixedWelfare_basis, show mixedWelfare S lam r e0 e0 = pureWelfare S lam r 0 0 from
        mixedWelfare_basis S lam r 0 0] at hlt
      exact le_of_lt hlt
  have hsum_le : ∑ i, ∑ j, ρ i * ζ j * pureWelfare S lam r i j ≤ pureWelfare S lam r 0 0 := by
    calc ∑ i, ∑ j, ρ i * ζ j * pureWelfare S lam r i j
        ≤ ∑ i, ∑ j, ρ i * ζ j * pureWelfare S lam r 0 0 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hW_le i j) (mul_nonneg (hrho_nn i) (hzeta_nn j))
      _ = (∑ i, ρ i) * (∑ j, ζ j) * pureWelfare S lam r 0 0 := by
          have : ∀ i, ∑ j, ρ i * ζ j * pureWelfare S lam r 0 0 =
              ρ i * ((∑ j, ζ j) * pureWelfare S lam r 0 0) := by
            intro i
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [this, ← Finset.sum_mul]
          ring
      _ ≤ 1 * pureWelfare S lam r 0 0 := by
          have hprod : (∑ i, ρ i) * (∑ j, ζ j) ≤ 1 := by
            have h1 : 0 ≤ ∑ i, ρ i := Finset.sum_nonneg fun i _ => hrho_nn i
            have h2 : 0 ≤ ∑ j, ζ j := Finset.sum_nonneg fun j _ => hzeta_nn j
            nlinarith
          exact mul_le_mul_of_nonneg_right hprod (le_of_lt hW_pos)
      _ = pureWelfare S lam r 0 0 := one_mul _
  linarith

/-! ## 3. Lemma E.1 (CA Mixing Contraction) and Appendix E.4 (DMI Contraction) -/

/-- Correlated Agreement (CA) expected score `S_CA(P_{XY}) = (1/2) ∑ |P_{XY}(x,y) - P_X(x) P_Y(y)|`. -/
noncomputable def caScore {α β : Type*} [Fintype α] [Fintype β] (PXY : α → β → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, ∑ y : β, |PXY x y - (∑ y', PXY x y') * (∑ x', PXY x' y)|

/-- Joint distribution after applying an `α`-mixing manipulation with fresh distribution `μ`:
`P_{f(x), y}(x, y) = (1 - α) P_{XY}(x, y) + α μ(x) P_Y(y)`. -/
def mixedJoint {α β : Type*} [Fintype α] [Fintype β]
    (PXY : α → β → ℝ) (αRate : ℝ) (μ : α → ℝ) (x : α) (y : β) : ℝ :=
  (1 - αRate) * PXY x y + αRate * (μ x * ∑ x' : α, PXY x' y)

/-- **Lemma E.1 (Uniform contraction of CA under mixing manipulations):**
For `α ∈ [0, 1]` and `∑_x μ(x) = 1`, `S_CA(f(x), y) = (1 - α) · S_CA(x, y)`. -/
theorem lemma_E_1_ca_mixing_contraction {α β : Type*} [Fintype α] [Fintype β]
    (PXY : α → β → ℝ) {αRate : ℝ} (hα : αRate ≤ 1)
    (μ : α → ℝ) (hμ : ∑ x : α, μ x = 1)
    (hP : ∑ x : α, ∑ y : β, PXY x y = 1) :
    caScore (mixedJoint PXY αRate μ) = (1 - αRate) * caScore PXY := by
  have hmargY : ∀ y : β, ∑ x : α, mixedJoint PXY αRate μ x y = ∑ x : α, PXY x y := by
    intro y
    unfold mixedJoint
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hμ, one_mul]
    ring
  have hmargX : ∀ x : α, ∑ y : β, mixedJoint PXY αRate μ x y =
      (1 - αRate) * (∑ y : β, PXY x y) + αRate * μ x := by
    intro x
    unfold mixedJoint
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsumY : ∑ y : β, ∑ x' : α, PXY x' y = 1 := by
      rw [Finset.sum_comm]; exact hP
    rw [hsumY, mul_one]
  unfold caScore
  have hterm : ∀ x y,
      |mixedJoint PXY αRate μ x y -
          (∑ y', mixedJoint PXY αRate μ x y') * (∑ x', mixedJoint PXY αRate μ x' y)| =
        (1 - αRate) * |PXY x y - (∑ y', PXY x y') * (∑ x', PXY x' y)| := by
    intro x y
    rw [hmargX x, hmargY y]
    unfold mixedJoint
    have hfact :
        (1 - αRate) * PXY x y + αRate * (μ x * ∑ x', PXY x' y) -
          ((1 - αRate) * (∑ y', PXY x y') + αRate * μ x) * (∑ x', PXY x' y) =
          (1 - αRate) * (PXY x y - (∑ y', PXY x y') * (∑ x', PXY x' y)) := by ring
    rw [hfact, abs_mul, abs_of_nonneg (by linarith)]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Determinant-based Mutual Information (DMI) score `S_DMI(P) := |det P|` (Appendix E.4). -/
noncomputable def dmiScore {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  |P.det|

/-- **Appendix E.4 (DMI Multiplicative Contraction):**
Under any stochastic channel `T`, `S_DMI(T P) = |det T| · S_DMI(P)`. -/
theorem dmi_stochastic_contraction {m : ℕ} (T P : Matrix (Fin m) (Fin m) ℝ) :
    dmiScore (T * P) = |T.det| * dmiScore P := by
  unfold dmiScore
  rw [Matrix.det_mul, abs_mul]

end Speakeasy
