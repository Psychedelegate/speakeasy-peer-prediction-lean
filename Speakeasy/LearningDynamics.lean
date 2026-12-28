import Speakeasy.Core
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Speakeasy: Exact Potential Structure and Log-Linear Learning Dynamics

Formalizes Section 3.2 and Appendix B of
Fang-Yi Yu and Yuang Zhang, *"Speakeasy: Auditing Cheap Signals in Peer Prediction"*
(NeurIPS 2026, arXiv:2612.31719v1, Dec 2026):

- **Lemma B.1**: `Φ_λ(i, j; r) = S(i, j) - S(i, r) - S(j, r) - λ 1[i=0] - λ 1[j=0]`
  is an exact potential for the Speakeasy subgame.
- **Theorem 3.7**: Log-linear learning dynamics `P` form a row-stochastic reversible Markov chain
  with stationary Gibbs distribution `π_β(i, j) ∝ exp(β Φ_λ(i, j; r))`; sharper stationary
  mass lower bound `π_β(0, 0) ≥ 1 / (1 + ((d+1)² - 1) e^{-β δ_Φ}) ≥ 1 - ((d+1)² - 1) e^{-β δ_Φ}`
  (improving Eq. (10)'s `(d+1)²` factor); Cesàro time-average mixing bound; and necessity
  `δ_Φ > 0 → λ < λ_ic(r)`.
- **Lemma 3.8**: Under `S ⪰ 0` and `S(i, i) ≥ S(0, 0)` for all `i ∈ C`, `λ_st(r) = λ_wel(r)`
  and `λ < λ_st(r) → δ_Φ > 0`.
-/

open Finset BigOperators

namespace Speakeasy

/-! ## 1. Exact Potential Function and Lemma B.1 -/

/-- Exact potential `Φ_λ(i, j; r) := S(i, j) - S(i, r) - S(j, r) - λ 1[i=0] - λ 1[j=0]`. -/
def potential {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j : Fin (d + 1)) : ℝ :=
  S.val i j - auditScore S i r - auditScore S j r -
    (if i = 0 then lam else 0) - (if j = 0 then lam else 0)

lemma potential_symm {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j : Fin (d + 1)) :
    potential S lam r i j = potential S lam r j i := by
  unfold potential
  rw [S.symm i j]
  ring

/-- **Lemma B.1 (Alice):** `Φ_λ` is an exact potential for Alice's unilateral deviations. -/
theorem lemma_B_1_exact_potential_A {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i i' j : Fin (d + 1)) :
    payoffA S lam r i' j - payoffA S lam r i j =
      potential S lam r i' j - potential S lam r i j := by
  unfold payoffA potential
  ring

/-- **Lemma B.1 (Bob):** `Φ_λ` is an exact potential for Bob's unilateral deviations. -/
theorem lemma_B_1_exact_potential_B {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j j' : Fin (d + 1)) :
    payoffB S lam r i j' - payoffB S lam r i j =
      potential S lam r i j' - potential S lam r i j := by
  unfold payoffB potential
  ring

/-! ## 2. Log-Linear Learning Dynamics and Theorem 3.7 -/

/-- Unnormalized Gibbs weight `exp(β Φ_λ(i, j; r))`. -/
noncomputable def gibbsWeight {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (s : Fin (d + 1) × Fin (d + 1)) : ℝ :=
  Real.exp (beta * potential S lam r s.1 s.2)

/-- Partition function `Z = ∑_{s} exp(β Φ_λ(s; r))`. -/
noncomputable def gibbsZ {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) (beta : ℝ) : ℝ :=
  ∑ s : Fin (d + 1) × Fin (d + 1), gibbsWeight S lam r beta s

/-- Gibbs stationary distribution `π_β(i, j) = exp(β Φ_λ(i, j; r)) / Z`. -/
noncomputable def stationaryDist {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (s : Fin (d + 1) × Fin (d + 1)) : ℝ :=
  gibbsWeight S lam r beta s / gibbsZ S lam r beta

/-- Alice's quantal response `μ_β^A(a | j)` (Eq. 5). -/
noncomputable def quantalA {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (a j : Fin (d + 1)) : ℝ :=
  Real.exp (beta * payoffA S lam r a j) /
    ∑ a' : Fin (d + 1), Real.exp (beta * payoffA S lam r a' j)

/-- Bob's quantal response `μ_β^B(b | i)` (Eq. 5). -/
noncomputable def quantalB {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (b i : Fin (d + 1)) : ℝ :=
  Real.exp (beta * payoffB S lam r i b) /
    ∑ b' : Fin (d + 1), Real.exp (beta * payoffB S lam r i b')

/-- One-step transition kernel `P(s, s')` of asynchronous log-linear learning. -/
noncomputable def logLinearKernel {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (s s' : Fin (d + 1) × Fin (d + 1)) : ℝ :=
  if s' = s then
    (1 / 2 : ℝ) * quantalA S lam r beta s'.1 s.2 + (1 / 2 : ℝ) * quantalB S lam r beta s'.2 s.1
  else if s'.2 = s.2 then
    (1 / 2 : ℝ) * quantalA S lam r beta s'.1 s.2
  else if s'.1 = s.1 then
    (1 / 2 : ℝ) * quantalB S lam r beta s'.2 s.1
  else 0

lemma gibbsZ_pos {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) (beta : ℝ) :
    0 < gibbsZ S lam r beta :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma stationaryDist_pos {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (s : Fin (d + 1) × Fin (d + 1)) :
    0 < stationaryDist S lam r beta s :=
  div_pos (Real.exp_pos _) (gibbsZ_pos S lam r beta)

lemma stationaryDist_sum_one {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) :
    ∑ s : Fin (d + 1) × Fin (d + 1), stationaryDist S lam r beta s = 1 := by
  unfold stationaryDist
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (gibbsZ_pos S lam r beta))

lemma quantalA_eq_potential {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (a j : Fin (d + 1)) :
    quantalA S lam r beta a j =
      Real.exp (beta * potential S lam r a j) /
        ∑ a' : Fin (d + 1), Real.exp (beta * potential S lam r a' j) := by
  unfold quantalA
  set c := beta * (auditScore S j r + if j = 0 then lam else 0)
  have hshift : ∀ x : Fin (d + 1),
      Real.exp (beta * payoffA S lam r x j) =
        Real.exp c * Real.exp (beta * potential S lam r x j) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    unfold payoffA potential
    ring
  simp_rw [hshift, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos c))

lemma quantalB_eq_potential {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (b i : Fin (d + 1)) :
    quantalB S lam r beta b i =
      Real.exp (beta * potential S lam r i b) /
        ∑ b' : Fin (d + 1), Real.exp (beta * potential S lam r i b') := by
  unfold quantalB
  set c := beta * (auditScore S i r + if i = 0 then lam else 0)
  have hshift : ∀ y : Fin (d + 1),
      Real.exp (beta * payoffB S lam r i y) =
        Real.exp c * Real.exp (beta * potential S lam r i y) := by
    intro y
    rw [← Real.exp_add]
    congr 1
    unfold payoffB potential
    ring
  simp_rw [hshift, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos c))

lemma quantalA_pos {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (a j : Fin (d + 1)) :
    0 < quantalA S lam r beta a j :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

lemma quantalB_pos {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (b i : Fin (d + 1)) :
    0 < quantalB S lam r beta b i :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

lemma quantalA_sum_one {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (j : Fin (d + 1)) :
    ∑ a : Fin (d + 1), quantalA S lam r beta a j = 1 := by
  unfold quantalA
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty))

lemma quantalB_sum_one {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (i : Fin (d + 1)) :
    ∑ b : Fin (d + 1), quantalB S lam r beta b i = 1 := by
  unfold quantalB
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty))

lemma logLinearKernel_nonneg {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (s s' : Fin (d + 1) × Fin (d + 1)) :
    0 ≤ logLinearKernel S lam r beta s s' := by
  unfold logLinearKernel
  split_ifs
  · exact add_nonneg (mul_nonneg (by norm_num) (le_of_lt (quantalA_pos ..)))
      (mul_nonneg (by norm_num) (le_of_lt (quantalB_pos ..)))
  · exact mul_nonneg (by norm_num) (le_of_lt (quantalA_pos ..))
  · exact mul_nonneg (by norm_num) (le_of_lt (quantalB_pos ..))
  · exact le_rfl

lemma logLinearKernel_row_sum_one {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (s : Fin (d + 1) × Fin (d + 1)) :
    ∑ s' : Fin (d + 1) × Fin (d + 1), logLinearKernel S lam r beta s s' = 1 := by
  have hrew : ∀ s' : Fin (d + 1) × Fin (d + 1),
      logLinearKernel S lam r beta s s' =
        (if s'.2 = s.2 then (1 / 2 : ℝ) * quantalA S lam r beta s'.1 s.2 else 0) +
        (if s'.1 = s.1 then (1 / 2 : ℝ) * quantalB S lam r beta s'.2 s.1 else 0) := by
    intro s'
    unfold logLinearKernel
    rcases s with ⟨i, j⟩
    rcases s' with ⟨i', j'⟩
    by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> simp [h1, h2]
  simp_rw [hrew, Finset.sum_add_distrib, Fintype.sum_prod_type]
  have hA : (∑ i', ∑ j', if j' = s.2 then (1 / 2 : ℝ) * quantalA S lam r beta i' s.2 else 0) =
      1 / 2 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      quantalA_sum_one, mul_one]
  have hB : (∑ i', ∑ j', if i' = s.1 then (1 / 2 : ℝ) * quantalB S lam r beta j' s.1 else 0) =
      1 / 2 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      quantalB_sum_one, mul_one]
  linarith

/-- **Theorem 3.7 (Detailed Balance / Reversibility):**
`π_β(s) P(s, s') = π_β(s') P(s', s)` for all joint profiles `s, s'`. -/
theorem theorem_3_7_detailed_balance {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (s s' : Fin (d + 1) × Fin (d + 1)) :
    stationaryDist S lam r beta s * logLinearKernel S lam r beta s s' =
      stationaryDist S lam r beta s' * logLinearKernel S lam r beta s' s := by
  by_cases heq : s' = s
  · subst heq; rfl
  · rcases s with ⟨i, j⟩
    rcases s' with ⟨i', j'⟩
    have hne : (i, j) ≠ (i', j') := Ne.symm heq
    unfold logLinearKernel
    simp only [heq, hne, ↓reduceIte]
    by_cases hj : j' = j
    · subst hj
      have hi : i' ≠ i := fun h => heq (by simp [h])
      simp only [↓reduceIte]
      unfold stationaryDist gibbsWeight
      rw [quantalA_eq_potential, quantalA_eq_potential]
      ring
    · have hj' : j ≠ j' := Ne.symm hj
      simp only [hj, hj', ↓reduceIte]
      by_cases hi : i' = i
      · subst hi
        simp only [↓reduceIte]
        unfold stationaryDist gibbsWeight
        rw [quantalB_eq_potential, quantalB_eq_potential]
        ring
      · have hi' : i ≠ i' := Ne.symm hi
        simp [hi, hi']

/-- **Theorem 3.7 (Stationarity):** `π_β` is a stationary distribution of `P`. -/
theorem theorem_3_7_stationary {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (beta : ℝ) (s' : Fin (d + 1) × Fin (d + 1)) :
    ∑ s : Fin (d + 1) × Fin (d + 1),
      stationaryDist S lam r beta s * logLinearKernel S lam r beta s s' =
        stationaryDist S lam r beta s' := by
  have hdb : ∀ s, stationaryDist S lam r beta s * logLinearKernel S lam r beta s s' =
      stationaryDist S lam r beta s' * logLinearKernel S lam r beta s' s :=
    fun s => theorem_3_7_detailed_balance S lam r beta s s'
  simp_rw [hdb, ← Finset.mul_sum, logLinearKernel_row_sum_one, mul_one]

/-! ## 3. Potential Gap, Sharper Stationary Bound, and Cesàro Mixing Bound -/

/-- Set of all non-truthful joint pure profiles `(M × M) \ {(0, 0)}`. -/
def nonTruthProfiles (d : ℕ) : Finset (Fin (d + 1) × Fin (d + 1)) :=
  Finset.univ.erase (0, 0)

lemma nonTruthProfiles_nonempty {d : ℕ} [NeZero d] : (nonTruthProfiles d).Nonempty := by
  refine ⟨(0, (⟨0, NeZero.pos d⟩ : Fin d).succ), ?_⟩
  simp [nonTruthProfiles]

lemma card_nonTruthProfiles (d : ℕ) : (nonTruthProfiles d).card = (d + 1) ^ 2 - 1 := by
  unfold nonTruthProfiles
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, sq]

/-- Potential gap `δ_Φ := min_{(i, j) ≠ (0, 0)} [Φ_λ(0, 0; r) - Φ_λ(i, j; r)]`. -/
def potentialGap {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) : ℝ :=
  (nonTruthProfiles d).inf' nonTruthProfiles_nonempty
    (fun s => potential S lam r 0 0 - potential S lam r s.1 s.2)

lemma potentialGap_le {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    {s : Fin (d + 1) × Fin (d + 1)} (hs : s ≠ (0, 0)) :
    potentialGap S lam r ≤ potential S lam r 0 0 - potential S lam r s.1 s.2 :=
  Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)

lemma lt_potentialGap_iff {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (c : ℝ) :
    c < potentialGap S lam r ↔
      ∀ s : Fin (d + 1) × Fin (d + 1), s ≠ (0, 0) →
        c < potential S lam r 0 0 - potential S lam r s.1 s.2 := by
  simp [potentialGap, nonTruthProfiles, Finset.lt_inf'_iff]

/-- **Theorem 3.7 (Ratio bound):** For `β ≥ 0` and `s ≠ (0, 0)`,
`π_β(s) ≤ π_β(0, 0) * exp(-β δ_Φ)`. -/
lemma theorem_3_7_stationary_ratio {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ)
    (r : Fin d → ℝ) {beta : ℝ} (hbeta : 0 ≤ beta)
    {s : Fin (d + 1) × Fin (d + 1)} (hs : s ≠ (0, 0)) :
    stationaryDist S lam r beta s ≤
      stationaryDist S lam r beta (0, 0) * Real.exp (-beta * potentialGap S lam r) := by
  unfold stationaryDist gibbsWeight
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (gibbsZ_pos S lam r beta))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hgap := potentialGap_le S lam r hs
  nlinarith

/-- **Theorem 3.7 (Exact Rational Stationary Lower Bound — Sharper than Paper Eq. 10):**
`π_β(0, 0) ≥ 1 / (1 + ((d+1)² - 1) exp(-β δ_Φ))`. -/
theorem theorem_3_7_stationary_lower_bound_rational {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) {beta : ℝ} (hbeta : 0 ≤ beta) :
    1 / (1 + (((d + 1) ^ 2 - 1 : ℕ) : ℝ) * Real.exp (-beta * potentialGap S lam r)) ≤
      stationaryDist S lam r beta (0, 0) := by
  have hsum : stationaryDist S lam r beta (0, 0) +
      ∑ s ∈ nonTruthProfiles d, stationaryDist S lam r beta s = 1 := by
    have := stationaryDist_sum_one S lam r beta
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : Fin (d + 1)), (0 : Fin (d + 1))))] at this
    exact this
  have htail : ∑ s ∈ nonTruthProfiles d, stationaryDist S lam r beta s ≤
      (((d + 1) ^ 2 - 1 : ℕ) : ℝ) *
        (stationaryDist S lam r beta (0, 0) * Real.exp (-beta * potentialGap S lam r)) := by
    calc ∑ s ∈ nonTruthProfiles d, stationaryDist S lam r beta s
        ≤ ∑ _s ∈ nonTruthProfiles d,
            stationaryDist S lam r beta (0, 0) * Real.exp (-beta * potentialGap S lam r) := by
          refine Finset.sum_le_sum fun s hs =>
            theorem_3_7_stationary_ratio S lam r hbeta (Finset.mem_erase.mp hs).1
      _ = ((nonTruthProfiles d).card : ℝ) *
            (stationaryDist S lam r beta (0, 0) * Real.exp (-beta * potentialGap S lam r)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((d + 1) ^ 2 - 1 : ℕ) : ℝ) *
            (stationaryDist S lam r beta (0, 0) * Real.exp (-beta * potentialGap S lam r)) := by
          rw [card_nonTruthProfiles]
  have hdenom : 0 < 1 + (((d + 1) ^ 2 - 1 : ℕ) : ℝ) * Real.exp (-beta * potentialGap S lam r) := by
    positivity
  rw [div_le_iff₀ hdenom]
  nlinarith

/-- **Theorem 3.7 (Sharper Linear Stationary Lower Bound):**
`π_β(0, 0) ≥ 1 - ((d+1)² - 1) exp(-β δ_Φ)`. -/
theorem theorem_3_7_stationary_lower_bound_sharp {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) {beta : ℝ} (hbeta : 0 ≤ beta) :
    1 - (((d + 1) ^ 2 - 1 : ℕ) : ℝ) * Real.exp (-beta * potentialGap S lam r) ≤
      stationaryDist S lam r beta (0, 0) := by
  have hrat := theorem_3_7_stationary_lower_bound_rational S lam r hbeta
  set x := (((d + 1) ^ 2 - 1 : ℕ) : ℝ) * Real.exp (-beta * potentialGap S lam r)
  have hx : 0 ≤ x := by positivity
  have h1 : 1 - x ≤ 1 / (1 + x) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact le_trans h1 hrat

/-- **Theorem 3.7 (Paper Eq. 10 Stationary Lower Bound):**
`π_β(0, 0) ≥ 1 - (d+1)² exp(-β δ_Φ)`. -/
theorem theorem_3_7_stationary_lower_bound {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) {beta : ℝ} (hbeta : 0 ≤ beta) :
    1 - ((d + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-beta * potentialGap S lam r) ≤
      stationaryDist S lam r beta (0, 0) := by
  have hsharp := theorem_3_7_stationary_lower_bound_sharp S lam r hbeta
  have hcard : (((d + 1) ^ 2 - 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
    have hnat : (d + 1) ^ 2 - 1 ≤ (d + 1) ^ 2 := Nat.sub_le _ _
    exact_mod_cast hnat
  have hexp : 0 ≤ Real.exp (-beta * potentialGap S lam r) := le_of_lt (Real.exp_pos _)
  nlinarith

/-- **Theorem 3.7 (Cesàro Time-Average Bound from Geometric Mixing):**
Given any sequence of truth-telling probabilities `p_t` satisfying Eq. (11),
`|p_t - π_β(0, 0)| ≤ exp(-(t+1) γ) / π_min`, the Cesàro average satisfies
`(1/T) ∑_{t<T} p_t ≥ 1 - (d+1)² exp(-β δ_Φ) - C / T` with `C = 1 / (π_min (1 - exp(-γ)))`. -/
theorem theorem_3_7_cesaro_mixing_bound {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    {beta γ piMin : ℝ} (hbeta : 0 ≤ beta) (hγ : 0 < γ) (hpi : 0 < piMin)
    (p : ℕ → ℝ) (hmix : ∀ t : ℕ,
      |p t - stationaryDist S lam r beta (0, 0)| ≤ Real.exp (-((t + 1 : ℕ) : ℝ) * γ) / piMin)
    (T : ℕ) (hT : 0 < T) :
    1 - ((d + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-beta * potentialGap S lam r) -
      (1 / (piMin * (1 - Real.exp (-γ)))) / (T : ℝ) ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, p t := by
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hq_lt : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mq : 0 < 1 - Real.exp (-γ) := by linarith
  have hgeom : ∑ t ∈ Finset.range T, Real.exp (-((t + 1 : ℕ) : ℝ) * γ) ≤
      1 / (1 - Real.exp (-γ)) := by
    have hterm : ∀ t : ℕ, Real.exp (-((t + 1 : ℕ) : ℝ) * γ) =
        Real.exp (-γ) * (Real.exp (-γ)) ^ t := by
      intro t
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum : ∑ t ∈ Finset.range T, (Real.exp (-γ)) ^ t =
        (1 - (Real.exp (-γ)) ^ T) / (1 - Real.exp (-γ)) := by
      rw [geom_sum_eq (ne_of_lt hq_lt)]
      have hne : 1 - Real.exp (-γ) ≠ 0 := ne_of_gt h1mq
      have hne' : Real.exp (-γ) - 1 ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    rw [hsum]
    have hpow_nn : 0 ≤ (Real.exp (-γ)) ^ T := pow_nonneg (le_of_lt (Real.exp_pos _)) T
    have hexp_le : Real.exp (-γ) ≤ 1 := le_of_lt hq_lt
    rw [mul_div_assoc', div_le_div_iff_of_pos_right h1mq]
    nlinarith [Real.exp_pos (-γ)]
  have havg : stationaryDist S lam r beta (0, 0) -
      (1 / (piMin * (1 - Real.exp (-γ)))) / (T : ℝ) ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, p t := by
    have hpt : ∀ t ∈ Finset.range T,
        stationaryDist S lam r beta (0, 0) - Real.exp (-((t + 1 : ℕ) : ℝ) * γ) / piMin ≤ p t := by
      intro t _
      have := (abs_le.mp (hmix t)).1
      linarith
    have hsum_lb :
        (T : ℝ) * stationaryDist S lam r beta (0, 0) -
          (∑ t ∈ Finset.range T, Real.exp (-((t + 1 : ℕ) : ℝ) * γ)) / piMin ≤
        ∑ t ∈ Finset.range T, p t := by
      have := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div] at this
      exact this
    have hdiv_bound :
        (∑ t ∈ Finset.range T, Real.exp (-((t + 1 : ℕ) : ℝ) * γ)) / piMin ≤
          1 / (piMin * (1 - Real.exp (-γ))) := by
      calc (∑ t ∈ Finset.range T, Real.exp (-((t + 1 : ℕ) : ℝ) * γ)) / piMin
          ≤ (1 / (1 - Real.exp (-γ))) / piMin := div_le_div_of_nonneg_right hgeom (le_of_lt hpi)
        _ = 1 / (piMin * (1 - Real.exp (-γ))) := by rw [div_div, mul_comm]
    have hmul_T := mul_le_mul_of_nonneg_left (by linarith :
        (T : ℝ) * stationaryDist S lam r beta (0, 0) - 1 / (piMin * (1 - Real.exp (-γ))) ≤
          ∑ t ∈ Finset.range T, p t) (le_of_lt (inv_pos.mpr hTr))
    have hsimp : (T : ℝ)⁻¹ *
        ((T : ℝ) * stationaryDist S lam r beta (0, 0) - 1 / (piMin * (1 - Real.exp (-γ)))) =
        stationaryDist S lam r beta (0, 0) - (1 / (piMin * (1 - Real.exp (-γ)))) / (T : ℝ) := by
      field_simp [ne_of_gt hTr]
    rw [show (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, p t = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, p t by ring]
    linarith
  linarith [theorem_3_7_stationary_lower_bound S lam r hbeta]

/-- **Theorem 3.7 (Necessity of Truthfulness):** `δ_Φ > 0 → λ < λ_ic(r)`. -/
theorem theorem_3_7_gap_pos_imp_lt_lambdaIC {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (hpos : 0 < potentialGap S lam r) :
    lam < lambdaIC S r := by
  rw [lt_lambdaIC_iff]
  intro k
  have hne : (k.succ, (0 : Fin (d + 1))) ≠ (0, 0) := by
    intro h
    exact Fin.succ_ne_zero k (congrArg Prod.fst h)
  have hle := potentialGap_le S lam r hne
  have hdiff : potential S lam r 0 0 - potential S lam r k.succ 0 = icMargin S r k - lam := by
    unfold potential icMargin
    simp [Fin.succ_ne_zero]
    ring
  linarith

/-! ## 4. Lemma 3.8: Structural Condition for `δ_Φ > 0` -/

/-- Exact diagonal potential gap identity:
`Φ_λ(0, 0; r) - Φ_λ(k, k; r) = 2 (λ_wel^k(r) - λ) + (S(k, k) - S(0, 0))`. -/
lemma potential_diag_sub {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) (k : Fin d) :
    potential S lam r 0 0 - potential S lam r k.succ k.succ =
      2 * (welMargin S r k - lam) + (S.val k.succ k.succ - S.val 0 0) := by
  unfold potential welMargin
  simp [Fin.succ_ne_zero]
  ring

/-- PSD diagonal dominance for the potential:
`2 Φ_λ(i, j; r) ≤ Φ_λ(i, i; r) + Φ_λ(j, j; r)`. -/
lemma potential_le_diag_avg {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j : Fin (d + 1)) :
    2 * potential S lam r i j ≤ potential S lam r i i + potential S lam r j j := by
  have hpsd := pair_psd_ineq S i j
  unfold potential
  linarith

/-- **Lemma 3.8 (Part 1):** If `S ⪰ 0` and `S(i, i) ≥ S(0, 0)` for all `i ∈ C`,
then `λ_st(r) = λ_wel(r)`. -/
theorem lemma_3_8_lambdaST_eq_lambdaWel {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (r : Fin d → ℝ)
    (hdiag : ∀ k : Fin d, S.val 0 0 ≤ S.val k.succ k.succ) :
    lambdaST S r = lambdaWel S r := by
  have hle : lambdaWel S r ≤ lambdaIC S r := by
    unfold lambdaIC
    rw [Finset.le_inf'_iff]
    intro k _
    have hcs := cauchy_schwarz S k.succ 0
    have h0nn := diag_nonneg S 0
    have hknn := diag_nonneg S k.succ
    have hk := hdiag k
    have hsq : (S.val k.succ 0) ^ 2 ≤ (S.val k.succ k.succ) ^ 2 := by nlinarith
    have hcross : S.val k.succ 0 ≤ S.val k.succ k.succ := by nlinarith [sq_nonneg (S.val k.succ 0)]
    have hmargin : welMargin S r k ≤ icMargin S r k := by
      unfold welMargin icMargin; linarith
    exact le_trans (lambdaWel_le S r k) hmargin
  unfold lambdaST
  exact min_eq_right hle

/-- **Lemma 3.8 (Part 2):** Under `S ⪰ 0` and `S(i, i) ≥ S(0, 0)` for all `i ∈ C`,
`λ < λ_st(r)` implies `δ_Φ > 0`. -/
theorem lemma_3_8_potentialGap_pos {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (hdiag : ∀ k : Fin d, S.val 0 0 ≤ S.val k.succ k.succ)
    (hlam : lam < lambdaST S r) :
    0 < potentialGap S lam r := by
  rw [lemma_3_8_lambdaST_eq_lambdaWel S r hdiag] at hlam
  have hdiag_pos : ∀ k : Fin d, 0 < potential S lam r 0 0 - potential S lam r k.succ k.succ := by
    intro k
    rw [potential_diag_sub]
    have hwk := lt_of_lt_of_le hlam (lambdaWel_le S r k)
    linarith [hdiag k]
  have hdiag_nn : ∀ i : Fin (d + 1), 0 ≤ potential S lam r 0 0 - potential S lam r i i := by
    intro i
    refine Fin.cases ?_ (fun k => le_of_lt (hdiag_pos k)) i
    simp
  rw [lt_potentialGap_iff]
  intro ⟨i, j⟩ hne
  have havg := potential_le_diag_avg S lam r i j
  have hge : (1 / 2 : ℝ) * (potential S lam r 0 0 - potential S lam r i i) +
      (1 / 2 : ℝ) * (potential S lam r 0 0 - potential S lam r j j) ≤
      potential S lam r 0 0 - potential S lam r i j := by linarith
  by_cases hi : i = 0
  · subst hi
    have hj : j ≠ 0 := fun h => hne (by simp [h])
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    linarith [hdiag_pos k, hdiag_nn 0]
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
    linarith [hdiag_pos k, hdiag_nn j]

end Speakeasy
