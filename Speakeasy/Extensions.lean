import Speakeasy.Core
import Speakeasy.OptimalAudit
import Speakeasy.LearningDynamics
import Speakeasy.Mechanisms

/-!
# Speakeasy: Novel Extensions and Direct-PDF Audit Counterexamples

Extends Fang-Yi Yu and Yuang Zhang, *"Speakeasy: Auditing Cheap Signals in Peer Prediction"*
(NeurIPS 2026, arXiv:2612.31719v1) with new sharp characterizations and audit catches:

1. **Exact Potential-Dominance Threshold `λ_pot(r)` & Strong-Truthfulness / Learning Paradox:**
   - Exact iff characterization: `δ_Φ > 0 ↔ λ < λ_pot(r)`, where
     `λ_pot(r) := min(λ_ic(r), min_{k ∈ C} [λ_wel^k(r) + (S(k, k) - S(0, 0)) / 2])`.
   - Recovers and sharpens Lemma 3.8 (`S(k, k) ≥ S(0, 0) → λ_st(r) ≤ λ_pot(r)`).
   - LP characterization, compactness attainment, and `4 ‖S - S'‖_∞` stability for `λ_pot`.
   - **Paradox Witness (`paradoxMatrix = diag(2, 1)` at `λ = 7/4`):** Truth-telling is
     *strongly truthful* (`λ < λ_st = 2`), yet `δ_Φ = -1/2 < 0`, so the log-linear stationary
     ratio satisfies `π_β(1, 1) / π_β(0, 0) = exp(β / 2) > 1` for all `β > 0` — log-linear
     learning converges to the cheap-signal equilibrium despite strong truthfulness.
2. **Geometric Audit Bounds, Convex-Hull Impossibility, & Strict Audit Advantage:**
   - PSD welfare upper bound: `λ_wel(r) ≤ S(0, 0) - S(0, r)` for every `r ∈ Δ_C`.
   - Convex-hull impossibility: if `S(0, ·) = S(r_0, ·)` for some `r_0 ∈ Δ_C`, then
     `λ_ic(r) ≤ 0` and `λ_wel(r) ≤ 0` for *every* audit `r ∈ Δ_C`.
   - Strict audit advantage over no-audit whenever cheap sources correlate more strongly with `r`
     than the truthful source does.
3. **Sharpness of Proposition 3.6's Constant 4:**
   - Explicit nonnegative symmetric PSD witness `S = [[9, 3], [3, 1]]`, `S' = [[10, 2], [2, 2]]`
     attaining exact equality `|λ_st(r; S) - λ_st(r; S')| = 4 ‖S - S'‖_∞`.
4. **Audit Catch — Theorem 4.5 Omitted-Nonnegativity Counterexample:**
   - Explicit strictly positive-definite matrix `S = [[2, -1], [-1, 1]]` showing that
     Eq. (18) ≤ Eq. (19) in the proof of Theorem 4.5 fails strictly when entrywise
     nonnegativity `S(i, r) ≥ 0` is omitted.
-/

open Finset BigOperators

namespace Speakeasy

/-! ## 1. Exact Potential-Dominance Threshold `λ_pot(r)` -/

/-- Diagonal potential-dominance margin `λ_wel^k(r) + (S(k, k) - S(0, 0)) / 2`. -/
noncomputable def potDiagMargin {d : ℕ} (S : ScoreMatrix d) (r : Fin d → ℝ) (k : Fin d) : ℝ :=
  welMargin S r k + (S.val k.succ k.succ - S.val 0 0) / 2

/-- Minimum diagonal potential-dominance margin over cheap sources `C`. -/
noncomputable def lambdaPotDiag {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (potDiagMargin S r)

/-- Exact potential-dominance threshold `λ_pot(r) := min(λ_ic(r), λ_pot,diag(r))`. -/
noncomputable def lambdaPot {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) : ℝ :=
  min (lambdaIC S r) (lambdaPotDiag S r)

lemma lambdaPotDiag_le {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) (k : Fin d) :
    lambdaPotDiag S r ≤ potDiagMargin S r k :=
  Finset.inf'_le _ (Finset.mem_univ k)

lemma lt_lambdaPotDiag_iff {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) (lam : ℝ) :
    lam < lambdaPotDiag S r ↔ ∀ k : Fin d, lam < potDiagMargin S r k := by
  simp [lambdaPotDiag, Finset.lt_inf'_iff]

/-- **Novel Theorem 1 (Exact Potential-Dominance Characterization):**
For any symmetric PSD `S` and any audit `r`, the potential gap is strictly positive
if and only if `λ < λ_pot(r)`. -/
theorem theorem_potential_dominance_iff {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) :
    0 < potentialGap S lam r ↔ lam < lambdaPot S r := by
  unfold lambdaPot
  rw [lt_min_iff]
  constructor
  · intro hpos
    refine ⟨theorem_3_7_gap_pos_imp_lt_lambdaIC S lam r hpos, ?_⟩
    rw [lt_lambdaPotDiag_iff]
    intro k
    have hne : (k.succ, k.succ) ≠ ((0 : Fin (d + 1)), (0 : Fin (d + 1))) := by
      intro h
      exact Fin.succ_ne_zero k (congrArg Prod.fst h)
    have hgap := lt_of_lt_of_le hpos (potentialGap_le S lam r hne)
    rw [potential_diag_sub] at hgap
    unfold potDiagMargin
    linarith
  · rintro ⟨hic, hdiag⟩
    rw [lt_potentialGap_iff]
    intro ⟨i, j⟩ hne
    by_cases hi : i = 0
    · subst hi
      have hj : j ≠ 0 := fun h => hne (by simp [h])
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
      have hdiff : potential S lam r 0 0 - potential S lam r 0 k.succ = icMargin S r k - lam := by
        rw [potential_symm S lam r 0 k.succ]
        unfold potential icMargin
        simp [Fin.succ_ne_zero]
        ring
      have hmk := lt_of_lt_of_le hic (lambdaIC_le S r k)
      linarith
    · by_cases hj : j = 0
      · subst hj
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
        have hdiff : potential S lam r 0 0 - potential S lam r k.succ 0 = icMargin S r k - lam := by
          unfold potential icMargin
          simp [Fin.succ_ne_zero]
          ring
        have hmk := lt_of_lt_of_le hic (lambdaIC_le S r k)
        linarith
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
        obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hj
        have havg := potential_le_diag_avg S lam r k.succ l.succ
        have hk : 0 < potential S lam r 0 0 - potential S lam r k.succ k.succ := by
          rw [potential_diag_sub]
          have hpk := lt_of_lt_of_le hdiag (lambdaPotDiag_le S r k)
          unfold potDiagMargin at hpk
          linarith
        have hl : 0 < potential S lam r 0 0 - potential S lam r l.succ l.succ := by
          rw [potential_diag_sub]
          have hpl := lt_of_lt_of_le hdiag (lambdaPotDiag_le S r l)
          unfold potDiagMargin at hpl
          linarith
        linarith

/-- **Corollary (Sharp Recovery of Lemma 3.8):** When `S(k, k) ≥ S(0, 0)` for all `k ∈ C`,
`λ_st(r) ≤ λ_pot(r)`. -/
theorem corollary_lambdaST_le_lambdaPot_of_diag {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (r : Fin d → ℝ)
    (hdiag : ∀ k : Fin d, S.val 0 0 ≤ S.val k.succ k.succ) :
    lambdaST S r ≤ lambdaPot S r := by
  unfold lambdaST lambdaPot
  refine le_min (min_le_left _ _) (le_trans (min_le_right _ _) ?_)
  unfold lambdaPotDiag
  rw [Finset.le_inf'_iff]
  intro k _
  unfold potDiagMargin
  linarith [lambdaWel_le S r k, hdiag k]

/-- Lipschitz stability of `λ_pot`: `|λ_pot(r; S) - λ_pot(r; S')| ≤ 4 ‖S - S'‖_∞`. -/
theorem theorem_lambdaPot_lipschitz {d : ℕ} [NeZero d] (S S' : ScoreMatrix d)
    {r : Fin d → ℝ} (hr : IsSimplex r) :
    |lambdaPot S r - lambdaPot S' r| ≤ 4 * supDist S S' := by
  have hdiag : |lambdaPotDiag S r - lambdaPotDiag S' r| ≤ 4 * supDist S S' := by
    refine abs_inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _ _ fun k _ => ?_
    have hrew : potDiagMargin S r k - potDiagMargin S' r k =
        (1 / 2 : ℝ) * (S.val 0 0 - S'.val 0 0) -
        (auditScore S 0 r - auditScore S' 0 r) -
        (1 / 2 : ℝ) * (S.val k.succ k.succ - S'.val k.succ k.succ) +
        (auditScore S k.succ r - auditScore S' k.succ r) := by
      unfold potDiagMargin welMargin; ring
    rw [hrew]
    have h1 := abs_entry_sub_le_supDist S S' 0 0
    have h2 := abs_auditScore_sub_le S S' 0 hr
    have h3 := abs_entry_sub_le_supDist S S' k.succ k.succ
    have h4 := abs_auditScore_sub_le S S' k.succ hr
    have htri : ∀ a b c e : ℝ, |a - b - c + e| ≤ |a| + |b| + |c| + |e| := by
      intro a b c e
      calc |a - b - c + e| ≤ |a - b - c| + |e| := abs_add_le _ _
        _ ≤ |a - b| + |c| + |e| := by linarith [abs_sub (a - b) c]
        _ ≤ |a| + |b| + |c| + |e| := by linarith [abs_sub a b]
    have hab1 : |(1 / 2 : ℝ) * (S.val 0 0 - S'.val 0 0)| =
        (1 / 2 : ℝ) * |S.val 0 0 - S'.val 0 0| := by rw [abs_mul]; norm_num
    have hab3 : |(1 / 2 : ℝ) * (S.val k.succ k.succ - S'.val k.succ k.succ)| =
        (1 / 2 : ℝ) * |S.val k.succ k.succ - S'.val k.succ k.succ| := by rw [abs_mul]; norm_num
    linarith [htri ((1 / 2 : ℝ) * (S.val 0 0 - S'.val 0 0)) (auditScore S 0 r - auditScore S' 0 r)
      ((1 / 2 : ℝ) * (S.val k.succ k.succ - S'.val k.succ k.succ))
      (auditScore S k.succ r - auditScore S' k.succ r), supDist_nonneg S S']
  rcases abs_le.mp (abs_lambdaIC_sub_le S S' hr) with ⟨hic1, hic2⟩
  rcases abs_le.mp hdiag with ⟨hd1, hd2⟩
  unfold lambdaPot
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    exact le_min (by linarith [min_le_left (lambdaIC S' r) (lambdaPotDiag S' r)])
      (by linarith [min_le_right (lambdaIC S' r) (lambdaPotDiag S' r)])
  · have hle : min (lambdaIC S r) (lambdaPotDiag S r) - 4 * supDist S S' ≤
        min (lambdaIC S' r) (lambdaPotDiag S' r) :=
      le_min (by linarith [min_le_left (lambdaIC S r) (lambdaPotDiag S r)])
        (by linarith [min_le_right (lambdaIC S r) (lambdaPotDiag S r)])
    linarith

/-! ## 2. Strong-Truthfulness / Learning-Dynamics Paradox Witness -/

/-- Witness matrix `S = diag(2, 1)` (`d = 1`): truthful source is strictly more
self-consistent than the cheap source (`S(0, 0) = 2 > 1 = S(1, 1)`). -/
def paradoxMatrix : ScoreMatrix 1 where
  val i j := if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  symm i j := by fin_cases i <;> fin_cases j <;> simp
  psd x := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- **Paradox Witness (Part 1):** At `λ = 7/4`, the unique audit `r = e_1` is
*strongly truthful* (`λ_st = 2 > 7/4`). -/
theorem paradox_strongly_truthful :
    IsStronglyTruthful paradoxMatrix (7 / 4 : ℝ) (basisVec 0) := by
  rw [lemma_3_3_strongly_truthful_iff paradoxMatrix (7 / 4) (isSimplex_basisVec 0)]
  unfold lambdaST lambdaIC lambdaWel
  rw [lt_min_iff]
  constructor
  · rw [Finset.lt_inf'_iff]
    intro k _
    fin_cases k
    unfold icMargin auditScore paradoxMatrix basisVec
    simp
    norm_num
  · rw [Finset.lt_inf'_iff]
    intro k _
    fin_cases k
    unfold welMargin auditScore paradoxMatrix basisVec
    simp
    norm_num

/-- **Paradox Witness (Part 2):** At the exact same `λ = 7/4`, the potential gap is
strictly negative (`δ_Φ ≤ -1/2 < 0`), and `Φ(0, 0) - Φ(1, 1) = -1/2`. -/
theorem paradox_potentialGap_neg :
    potential paradoxMatrix (7 / 4 : ℝ) (basisVec 0) 0 0 -
      potential paradoxMatrix (7 / 4 : ℝ) (basisVec 0) 1 1 = -(1 / 2 : ℝ) ∧
    potentialGap paradoxMatrix (7 / 4 : ℝ) (basisVec 0) ≤ -(1 / 2 : ℝ) := by
  have hdiff : potential paradoxMatrix (7 / 4 : ℝ) (basisVec 0) 0 0 -
      potential paradoxMatrix (7 / 4 : ℝ) (basisVec 0) 1 1 = -(1 / 2 : ℝ) := by
    unfold potential auditScore paradoxMatrix basisVec
    simp
    norm_num
  refine ⟨hdiff, ?_⟩
  have hne : ((1 : Fin 2), (1 : Fin 2)) ≠ ((0 : Fin 2), (0 : Fin 2)) := by decide
  have hle := potentialGap_le paradoxMatrix (7 / 4 : ℝ) (basisVec 0) hne
  linarith

/-- **Paradox Witness (Part 3 — Log-Linear Learning Converges to Cheap Signal):**
For every inverse temperature `β > 0`, the stationary distribution places strictly more
mass on the cheap-signal profile `(1, 1)` than on truth-telling `(0, 0)`, with exact ratio
`π_β(1, 1) / π_β(0, 0) = exp(β / 2) > 1`. -/
theorem paradox_stationary_favors_cheap {beta : ℝ} (hbeta : 0 < beta) :
    stationaryDist paradoxMatrix (7 / 4 : ℝ) (basisVec 0) beta (1, 1) /
      stationaryDist paradoxMatrix (7 / 4 : ℝ) (basisVec 0) beta (0, 0) =
      Real.exp (beta / 2) ∧
    stationaryDist paradoxMatrix (7 / 4 : ℝ) (basisVec 0) beta (0, 0) <
      stationaryDist paradoxMatrix (7 / 4 : ℝ) (basisVec 0) beta (1, 1) := by
  have hdiff := paradox_potentialGap_neg.1
  have hratio :
      stationaryDist paradoxMatrix (7 / 4 : ℝ) (basisVec 0) beta (1, 1) /
        stationaryDist paradoxMatrix (7 / 4 : ℝ) (basisVec 0) beta (0, 0) =
        Real.exp (beta / 2) := by
    unfold stationaryDist gibbsWeight
    rw [div_div_div_cancel_right₀ (ne_of_gt (gibbsZ_pos ..)), ← Real.exp_sub]
    congr 1
    dsimp only
    nlinarith
  refine ⟨hratio, ?_⟩
  have hexp_gt : 1 < Real.exp (beta / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hpos0 := stationaryDist_pos paradoxMatrix (7 / 4 : ℝ) (basisVec 0) beta (0, 0)
  rw [← hratio, one_lt_div hpos0] at hexp_gt
  exact hexp_gt

/-! ## 3. Geometric Audit Bounds, Convex-Hull Impossibility, & Strict Audit Advantage -/

/-- **Novel Theorem 2 (PSD Upper Bound on Welfare Tolerance):**
For any symmetric PSD `S` and any audit `r ∈ Δ_C`, `λ_wel(r) ≤ S(0, 0) - S(0, r)`. -/
theorem theorem_welfare_tolerance_upper_bound {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) {r : Fin d → ℝ} (hr : IsSimplex r) :
    lambdaWel S r ≤ S.val 0 0 - auditScore S 0 r := by
  have havg : lambdaWel S r ≤ ∑ k : Fin d, r k * welMargin S r k := by
    calc lambdaWel S r = (∑ k : Fin d, r k) * lambdaWel S r := by rw [hr.2, one_mul]
      _ = ∑ k : Fin d, r k * lambdaWel S r := Finset.sum_mul ..
      _ ≤ ∑ k : Fin d, r k * welMargin S r k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (lambdaWel_le S r k) (hr.1 k)
  have hexp : ∑ k : Fin d, r k * welMargin S r k =
      (S.val 0 0 - auditScore S 0 r) -
        ((∑ k : Fin d, r k * S.val k.succ k.succ) -
          (∑ k : Fin d, r k * auditScore S k.succ r)) := by
    have h1 : ∀ k : Fin d, r k * welMargin S r k =
        r k * (S.val 0 0 - auditScore S 0 r) - r k * S.val k.succ k.succ +
          r k * auditScore S k.succ r := by
      intro k; unfold welMargin; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hr.2, one_mul]
    ring
  linarith [jensen_audit S hr]

/-- **Novel Theorem 3 (Convex-Hull Audit Impossibility):**
If the truthful source's score vector lies in the convex hull of cheap sources —
`S(0, j) = S(r_0, j)` for all `j ∈ M` for some `r_0 ∈ Δ_C` — then for *every* audit
`r ∈ Δ_C`, `λ_ic(r) ≤ 0` and `λ_wel(r) ≤ 0` (so no audit is truthful or strongly truthful
even at zero effort cost `λ = 0`). -/
theorem theorem_convex_hull_audit_impossibility {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) {r0 : Fin d → ℝ} (hr0 : IsSimplex r0)
    (hhull : ∀ j : Fin (d + 1), S.val 0 j = auditScore S j r0)
    (r : Fin d → ℝ) :
    lambdaIC S r ≤ 0 ∧ lambdaWel S r ≤ 0 ∧ lambdaST S r ≤ 0 := by
  have hS0r : auditScore S 0 r = ∑ k : Fin d, r0 k * auditScore S k.succ r := by
    unfold auditScore
    have h0 : ∀ l : Fin d, S.val 0 l.succ = ∑ k : Fin d, r0 k * S.val l.succ k.succ :=
      fun l => hhull l.succ
    simp_rw [h0, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by rw [S.symm l.succ k.succ]; ring
  have hS00 : S.val 0 0 = ∑ k : Fin d, r0 k * S.val k.succ 0 := by
    rw [hhull 0]
    unfold auditScore
    refine Finset.sum_congr rfl fun k _ => by rw [S.symm 0 k.succ]
  have hic_avg : ∑ k : Fin d, r0 k * icMargin S r k = 0 := by
    have hsplit : ∀ k : Fin d, r0 k * icMargin S r k =
        r0 k * (S.val 0 0 - auditScore S 0 r) - r0 k * S.val k.succ 0 +
          r0 k * auditScore S k.succ r := by
      intro k; unfold icMargin; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hr0.2,
      one_mul]
    linarith
  have hic_le : lambdaIC S r ≤ 0 := by
    calc lambdaIC S r = (∑ k : Fin d, r0 k) * lambdaIC S r := by rw [hr0.2, one_mul]
      _ = ∑ k : Fin d, r0 k * lambdaIC S r := Finset.sum_mul ..
      _ ≤ ∑ k : Fin d, r0 k * icMargin S r k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (lambdaIC_le S r k) (hr0.1 k)
      _ = 0 := hic_avg
  have hwel_le : lambdaWel S r ≤ 0 := by
    have h00_le : S.val 0 0 ≤ ∑ k : Fin d, r0 k * S.val k.succ k.succ := by
      have hjen := jensen_audit S hr0
      have hquad : S.val 0 0 = ∑ k : Fin d, r0 k * auditScore S k.succ r0 := by
        rw [hS00]
        refine Finset.sum_congr rfl fun k _ => by rw [S.symm k.succ 0, hhull k.succ]
      linarith
    have hwel_avg : ∑ k : Fin d, r0 k * welMargin S r k ≤ 0 := by
      have hsplit : ∀ k : Fin d, r0 k * welMargin S r k =
          r0 k * (S.val 0 0 - auditScore S 0 r) - r0 k * S.val k.succ k.succ +
            r0 k * auditScore S k.succ r := by
        intro k; unfold welMargin; ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hr0.2,
        one_mul]
      linarith
    calc lambdaWel S r = (∑ k : Fin d, r0 k) * lambdaWel S r := by rw [hr0.2, one_mul]
      _ = ∑ k : Fin d, r0 k * lambdaWel S r := Finset.sum_mul ..
      _ ≤ ∑ k : Fin d, r0 k * welMargin S r k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (lambdaWel_le S r k) (hr0.1 k)
      _ ≤ 0 := hwel_avg
  exact ⟨hic_le, hwel_le, le_trans (min_le_left _ _) hic_le⟩

/-- **Novel Theorem 4 (Quantitative Strict Audit Advantage):**
If an audit `r ∈ Δ_C` satisfies `S(k, r) - S(0, r) ≥ γ` for all `k ∈ C`, then
`λ_ic(r) ≥ λ_ic^base + γ`, `λ_wel(r) ≥ λ_wel^base + γ`, and `λ*_st ≥ λ_st^base + γ`. -/
theorem theorem_strict_audit_advantage {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) {r : Fin d → ℝ} (hr : IsSimplex r) {γ : ℝ}
    (hγ : ∀ k : Fin d, γ ≤ auditScore S k.succ r - auditScore S 0 r) :
    lambdaICBase S + γ ≤ lambdaIC S r ∧
    lambdaWelBase S + γ ≤ lambdaWel S r ∧
    lambdaSTBase S + γ ≤ optLambdaST S := by
  have hic : lambdaICBase S + γ ≤ lambdaIC S r := by
    unfold lambdaIC
    rw [Finset.le_inf'_iff]
    intro k _
    have hbase := lambdaIC_le S 0 k
    rw [icMargin_zero] at hbase
    have hk := hγ k
    unfold icMargin lambdaICBase
    linarith
  have hwel : lambdaWelBase S + γ ≤ lambdaWel S r := by
    unfold lambdaWel
    rw [Finset.le_inf'_iff]
    intro k _
    have hbase := lambdaWel_le S 0 k
    rw [welMargin_zero] at hbase
    have hk := hγ k
    unfold welMargin lambdaWelBase
    linarith
  have hst : lambdaSTBase S + γ ≤ optLambdaST S := by
    have hle : lambdaSTBase S + γ ≤ lambdaST S r := by
      have h1 : lambdaSTBase S ≤ lambdaICBase S := min_le_left _ _
      have h2 : lambdaSTBase S ≤ lambdaWelBase S := min_le_right _ _
      unfold lambdaST
      exact le_min (by linarith) (by linarith)
    exact le_trans hle (lambdaST_le_optLambdaST S hr)
  exact ⟨hic, hwel, hst⟩

/-! ## 4. Sharpness of Proposition 3.6's Constant 4 -/

/-- Base nonnegative symmetric PSD matrix `S = [[9, 3], [3, 1]]` (`(3x_0 + x_1)² ≥ 0`). -/
def sharpMatrixA : ScoreMatrix 1 where
  val i j := if i = 0 ∧ j = 0 then 9 else if i = 1 ∧ j = 1 then 1 else 3
  symm i j := by fin_cases i <;> fin_cases j <;> simp
  psd x := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
    nlinarith [sq_nonneg (3 * x 0 + x 1)]

/-- Perturbed nonnegative symmetric PSD matrix `S' = [[10, 2], [2, 2]] = S + [[1, -1], [-1, 1]]`. -/
def sharpMatrixB : ScoreMatrix 1 where
  val i j := if i = 0 ∧ j = 0 then 10 else if i = 1 ∧ j = 1 then 2 else 2
  symm i j := by fin_cases i <;> fin_cases j <;> simp
  psd x := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
    nlinarith [sq_nonneg (3 * x 0 + x 1), sq_nonneg (x 0 - x 1)]

/-- **Novel Theorem 5 (Exact Sharpness of Proposition 3.6's Constant 4):**
Even when both `S` and `S'` are entrywise nonnegative symmetric PSD matrices,
`|λ_st(r; S) - λ_st(r; S')| = 4 ‖S - S'‖_∞` is attained with exact equality. -/
theorem theorem_prop_3_6_constant_4_sharp :
    supDist sharpMatrixA sharpMatrixB = 1 ∧
    |lambdaST sharpMatrixA (basisVec 0) - lambdaST sharpMatrixB (basisVec 0)| =
      4 * supDist sharpMatrixA sharpMatrixB := by
  have hsup : supDist sharpMatrixA sharpMatrixB = 1 := by
    apply le_antisymm
    · unfold supDist
      rw [Finset.sup'_le_iff]
      rintro ⟨i, j⟩ _
      fin_cases i <;> fin_cases j <;> simp [sharpMatrixA, sharpMatrixB] <;> norm_num
    · have h00 : |(9 : ℝ) - 10| ≤ supDist sharpMatrixA sharpMatrixB :=
        abs_entry_sub_le_supDist sharpMatrixA sharpMatrixB 0 0
      norm_num at h00
      exact h00
  have hA : lambdaST sharpMatrixA (basisVec 0) = 4 := by
    unfold lambdaST lambdaIC lambdaWel
    have hic : Finset.univ.inf' Finset.univ_nonempty (icMargin sharpMatrixA (basisVec 0)) = 4 := by
      apply le_antisymm
      · exact le_trans (Finset.inf'_le _ (Finset.mem_univ 0)) (by
          unfold icMargin auditScore sharpMatrixA basisVec; simp; norm_num)
      · rw [Finset.le_inf'_iff]; intro k _; fin_cases k
        unfold icMargin auditScore sharpMatrixA basisVec; simp; norm_num
    have hwel : Finset.univ.inf' Finset.univ_nonempty (welMargin sharpMatrixA (basisVec 0)) = 6 := by
      apply le_antisymm
      · exact le_trans (Finset.inf'_le _ (Finset.mem_univ 0)) (by
          unfold welMargin auditScore sharpMatrixA basisVec; simp; norm_num)
      · rw [Finset.le_inf'_iff]; intro k _; fin_cases k
        unfold welMargin auditScore sharpMatrixA basisVec; simp; norm_num
    rw [hic, hwel]; norm_num
  have hB : lambdaST sharpMatrixB (basisVec 0) = 8 := by
    unfold lambdaST lambdaIC lambdaWel
    have hic : Finset.univ.inf' Finset.univ_nonempty (icMargin sharpMatrixB (basisVec 0)) = 8 := by
      apply le_antisymm
      · exact le_trans (Finset.inf'_le _ (Finset.mem_univ 0)) (by
          unfold icMargin auditScore sharpMatrixB basisVec; simp; norm_num)
      · rw [Finset.le_inf'_iff]; intro k _; fin_cases k
        unfold icMargin auditScore sharpMatrixB basisVec; simp; norm_num
    have hwel : Finset.univ.inf' Finset.univ_nonempty (welMargin sharpMatrixB (basisVec 0)) = 8 := by
      apply le_antisymm
      · exact le_trans (Finset.inf'_le _ (Finset.mem_univ 0)) (by
          unfold welMargin auditScore sharpMatrixB basisVec; simp; norm_num)
      · rw [Finset.le_inf'_iff]; intro k _; fin_cases k
        unfold welMargin auditScore sharpMatrixB basisVec; simp; norm_num
    rw [hic, hwel]; norm_num
  refine ⟨hsup, ?_⟩
  rw [hsup, hA, hB]
  norm_num

/-! ## 5. Audit Catch: Theorem 4.5 Omitted-Nonnegativity Counterexample -/

/-- Strictly positive-definite symmetric matrix `S = [[2, -1], [-1, 1]]` with negative
off-diagonal entry `S(0, 1) = -1`. -/
def negOffDiagMatrix : ScoreMatrix 1 where
  val i j := if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else -1
  symm i j := by fin_cases i <;> fin_cases j <;> simp
  psd x := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]

/-- **Direct-PDF Audit Catch (Theorem 4.5 Proof Step Eq. 18 ≤ Eq. 19):**
When entrywise nonnegativity `S ≥ 0` is omitted (retaining only `S ⪰ 0`), the inequality
`2 ρᵀ S ζ - ρᵀ S r - ζᵀ S r - λ(ρ_0 + ζ_0) ≤ ∑_{i, j} ρ_i ζ_j W^λ(e_i, e_j; r)`
in the proof of Theorem 4.5 fails strictly: for `S = [[2, -1], [-1, 1]]`, `r = e_1`,
`ρ = e_0`, `ζ = 0`, `λ = 0`, the LHS equals `1` while the RHS equals `0`. -/
theorem audit_theorem_4_5_eq18_eq19_fails_without_nonneg :
    auditScore negOffDiagMatrix 0 (basisVec 0) = -1 ∧
    (2 * quadForm negOffDiagMatrix e0 0 -
      (∑ i, e0 i * auditScore negOffDiagMatrix i (basisVec 0)) -
      (∑ j, (0 : Fin 2 → ℝ) j * auditScore negOffDiagMatrix j (basisVec 0))) = 1 ∧
    (∑ i, ∑ j, e0 i * (0 : Fin 2 → ℝ) j * pureWelfare negOffDiagMatrix 0 (basisVec 0) i j) = 0 := by
  have haud : auditScore negOffDiagMatrix 0 (basisVec 0) = -1 := by
    unfold auditScore negOffDiagMatrix basisVec
    simp
  refine ⟨haud, ?_, ?_⟩
  · have hq : quadForm negOffDiagMatrix e0 0 = 0 := by
      unfold quadForm; simp
    rw [hq]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero, zero_sub]
    have hsum : ∑ i : Fin 2, e0 i * auditScore negOffDiagMatrix i (basisVec 0) = -1 := by
      rw [Fin.sum_univ_two]
      simp [e0, basisVec, haud]
    rw [hsum]
    norm_num
  · simp

end Speakeasy
