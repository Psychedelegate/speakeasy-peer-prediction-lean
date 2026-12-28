import Speakeasy.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Speakeasy: Optimal Audit Design and Sample Complexity

Formalizes Section 3.1 (Theorem 3.4 and Proposition 3.6) of
Fang-Yi Yu and Yuang Zhang, *"Speakeasy: Auditing Cheap Signals in Peer Prediction"*
(NeurIPS 2026, arXiv:2612.31719v1, Dec 2026):

- Compactness of the cheap-source audit simplex `Δ_C` and continuity of `λ_ic`, `λ_wel`, `λ_st`.
- **Theorem 3.4**: Existence of optimal and worst-case audits on `Δ_C`, the three cost regimes
  (all / some / no strongly truthful audits), and exact equivalence to the `(d + 1)`-variable,
  `2d`-constraint linear program.
- **Proposition 3.6**: Sup-norm Lipschitz stability `|λ_st(r; S) - λ_st(r; S')| ≤ 4 ‖S - S'‖_∞`,
  plug-in suboptimality `λ_st(r̄; S) ≥ λ*_st(S) - 8 ‖S̄ - S‖_∞`, and the exact sample-complexity
  threshold algebra `m ≥ 32 B² ε⁻² log(2(d+1)²/δ) → η ≤ ε / 8`.
-/

open Finset BigOperators

namespace Speakeasy

/-! ## 1. Compactness of the Audit Simplex and Continuity of Tolerances -/

/-- The cheap-source audit simplex `Δ_C ⊆ ℝ^d`. -/
def simplexSet (d : ℕ) : Set (Fin d → ℝ) :=
  {r | IsSimplex r}

lemma simplexSet_nonempty {d : ℕ} [NeZero d] : (simplexSet d).Nonempty :=
  ⟨basisVec ⟨0, NeZero.pos d⟩, isSimplex_basisVec _⟩

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isCompact_simplexSet (d : ℕ) : IsCompact (simplexSet d) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed {r : Fin d → ℝ | ∑ k : Fin d, r k = 1} :=
    isClosed_eq (continuous_sum_finset _ _ fun k _ => continuous_apply k) continuous_const
  have heq : simplexSet d =
      (Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1) ∩
        {r : Fin d → ℝ | ∑ k : Fin d, r k = 1} := by
    ext r
    simp only [simplexSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, true_implies]
    constructor
    · intro hr
      exact ⟨fun k => ⟨hr.1 k, simplex_le_one hr k⟩, hr.2⟩
    · rintro ⟨hIcc, hsum⟩
      exact ⟨fun k => (hIcc k).1, hsum⟩
  rw [heq]
  exact hbox.inter_right hclosed

lemma continuous_auditScore {d : ℕ} (S : ScoreMatrix d) (i : Fin (d + 1)) :
    Continuous (fun r : Fin d → ℝ => auditScore S i r) := by
  unfold auditScore
  exact continuous_sum_finset _ _ fun k _ => (continuous_apply k).mul continuous_const

lemma continuous_icMargin {d : ℕ} (S : ScoreMatrix d) (k : Fin d) :
    Continuous (fun r : Fin d → ℝ => icMargin S r k) := by
  unfold icMargin
  exact ((continuous_const.sub (continuous_auditScore S 0)).sub continuous_const).add
    (continuous_auditScore S k.succ)

lemma continuous_welMargin {d : ℕ} (S : ScoreMatrix d) (k : Fin d) :
    Continuous (fun r : Fin d → ℝ => welMargin S r k) := by
  unfold welMargin
  exact ((continuous_const.sub (continuous_auditScore S 0)).sub continuous_const).add
    (continuous_auditScore S k.succ)

lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hEq : (fun x => (Finset.cons a s ha).inf' hs (fun i => f i x)) =
          (fun x => min (f a x) (s.inf' hs' (fun i => f i x))) := by
        funext x
        exact Finset.inf'_cons (f := fun i => f i x) hs'
      rw [hEq]
      exact (hf a (Finset.mem_cons_self a s)).min
        (ih hs' fun i hi => hf i (Finset.mem_cons_of_mem hi))
    · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hsempty
      simpa using hf a (Finset.mem_cons_self a ∅)

lemma continuous_lambdaIC {d : ℕ} [NeZero d] (S : ScoreMatrix d) :
    Continuous (lambdaIC S) :=
  continuous_finset_inf' Finset.univ Finset.univ_nonempty (fun k r => icMargin S r k)
    (fun k _ => continuous_icMargin S k)

lemma continuous_lambdaWel {d : ℕ} [NeZero d] (S : ScoreMatrix d) :
    Continuous (lambdaWel S) :=
  continuous_finset_inf' Finset.univ Finset.univ_nonempty (fun k r => welMargin S r k)
    (fun k _ => continuous_welMargin S k)

lemma continuous_lambdaST {d : ℕ} [NeZero d] (S : ScoreMatrix d) :
    Continuous (lambdaST S) :=
  (continuous_lambdaIC S).min (continuous_lambdaWel S)

/-! ## 2. Theorem 3.4: Optimal Audit, Three Regimes, and LP Equivalence -/

/-- Existence of a maximizer `r* ∈ Δ_C` of `λ_st(r)`. -/
theorem exists_max_lambdaST {d : ℕ} [NeZero d] (S : ScoreMatrix d) :
    ∃ rStar ∈ simplexSet d, ∀ r ∈ simplexSet d, lambdaST S r ≤ lambdaST S rStar := by
  obtain ⟨rStar, hrStar, hmax⟩ :=
    (isCompact_simplexSet d).exists_isMaxOn simplexSet_nonempty
      (continuous_lambdaST S).continuousOn
  exact ⟨rStar, hrStar, fun r hr => hmax hr⟩

/-- Existence of a minimizer `r_min ∈ Δ_C` of `λ_st(r)`. -/
theorem exists_min_lambdaST {d : ℕ} [NeZero d] (S : ScoreMatrix d) :
    ∃ rMin ∈ simplexSet d, ∀ r ∈ simplexSet d, lambdaST S rMin ≤ lambdaST S r := by
  obtain ⟨rMin, hrMin, hmin⟩ :=
    (isCompact_simplexSet d).exists_isMinOn simplexSet_nonempty
      (continuous_lambdaST S).continuousOn
  exact ⟨rMin, hrMin, fun r hr => hmin hr⟩

/-- An optimal audit strategy `r* ∈ arg max_{r ∈ Δ_C} λ_st(r)`. -/
noncomputable def optAudit {d : ℕ} [NeZero d] (S : ScoreMatrix d) : Fin d → ℝ :=
  Classical.choose (exists_max_lambdaST S)

/-- Optimal strongly-truthful tolerance `λ*_st := max_{r ∈ Δ_C} λ_st(r)`. -/
noncomputable def optLambdaST {d : ℕ} [NeZero d] (S : ScoreMatrix d) : ℝ :=
  lambdaST S (optAudit S)

/-- A worst-case audit strategy `r_min ∈ arg min_{r ∈ Δ_C} λ_st(r)`. -/
noncomputable def minAudit {d : ℕ} [NeZero d] (S : ScoreMatrix d) : Fin d → ℝ :=
  Classical.choose (exists_min_lambdaST S)

/-- Minimum strongly-truthful tolerance `min_{r ∈ Δ_C} λ_st(r)`. -/
noncomputable def minLambdaST {d : ℕ} [NeZero d] (S : ScoreMatrix d) : ℝ :=
  lambdaST S (minAudit S)

lemma optAudit_isSimplex {d : ℕ} [NeZero d] (S : ScoreMatrix d) :
    IsSimplex (optAudit S) :=
  (Classical.choose_spec (exists_max_lambdaST S)).1

lemma lambdaST_le_optLambdaST {d : ℕ} [NeZero d] (S : ScoreMatrix d)
    {r : Fin d → ℝ} (hr : IsSimplex r) :
    lambdaST S r ≤ optLambdaST S :=
  (Classical.choose_spec (exists_max_lambdaST S)).2 r hr

lemma minAudit_isSimplex {d : ℕ} [NeZero d] (S : ScoreMatrix d) :
    IsSimplex (minAudit S) :=
  (Classical.choose_spec (exists_min_lambdaST S)).1

lemma minLambdaST_le_lambdaST {d : ℕ} [NeZero d] (S : ScoreMatrix d)
    {r : Fin d → ℝ} (hr : IsSimplex r) :
    minLambdaST S ≤ lambdaST S r :=
  (Classical.choose_spec (exists_min_lambdaST S)).2 r hr

/-- **Theorem 3.4 (Regime 1):** If `λ < min_{r ∈ Δ_C} λ_st(r)`, every audit strategy
is strongly truthful. -/
theorem theorem_3_4_regime_all {d : ℕ} [NeZero d] (S : ScoreMatrix d) {lam : ℝ}
    (h : lam < minLambdaST S) :
    ∀ r, IsSimplex r → IsStronglyTruthful S lam r := by
  intro r hr
  rw [lemma_3_3_strongly_truthful_iff S lam hr]
  exact lt_of_lt_of_le h (minLambdaST_le_lambdaST S hr)

/-- **Theorem 3.4 (Regime 2):** If `min_{r ∈ Δ_C} λ_st(r) ≤ λ < λ*_st`, some audit strategy
is strongly truthful and some audit strategy is not. -/
theorem theorem_3_4_regime_some {d : ℕ} [NeZero d] (S : ScoreMatrix d) {lam : ℝ}
    (hlo : minLambdaST S ≤ lam) (hhi : lam < optLambdaST S) :
    (∃ r, IsSimplex r ∧ IsStronglyTruthful S lam r) ∧
    (∃ r, IsSimplex r ∧ ¬ IsStronglyTruthful S lam r) := by
  refine ⟨⟨optAudit S, optAudit_isSimplex S, ?_⟩, ⟨minAudit S, minAudit_isSimplex S, ?_⟩⟩
  · exact (lemma_3_3_strongly_truthful_iff S lam (optAudit_isSimplex S)).2 hhi
  · rw [lemma_3_3_strongly_truthful_iff S lam (minAudit_isSimplex S)]
    exact not_lt.mpr hlo

/-- **Theorem 3.4 (Regime 3):** If `λ ≥ λ*_st`, no audit strategy is strongly truthful. -/
theorem theorem_3_4_regime_none {d : ℕ} [NeZero d] (S : ScoreMatrix d) {lam : ℝ}
    (h : optLambdaST S ≤ lam) :
    ∀ r, IsSimplex r → ¬ IsStronglyTruthful S lam r := by
  intro r hr
  rw [lemma_3_3_strongly_truthful_iff S lam hr]
  exact not_lt.mpr (le_trans (lambdaST_le_optLambdaST S hr) h)

/-- **Theorem 3.4 (Optimal Audit Guarantee):** `r*` is strongly truthful for every `λ < λ*_st`. -/
theorem theorem_3_4_optAudit_strongly_truthful {d : ℕ} [NeZero d] (S : ScoreMatrix d) {lam : ℝ}
    (h : lam < optLambdaST S) :
    IsStronglyTruthful S lam (optAudit S) :=
  (lemma_3_3_strongly_truthful_iff S lam (optAudit_isSimplex S)).2 h

/-- Feasibility in the `(d + 1)`-variable, `2d`-constraint linear program of Theorem 3.4. -/
def IsAuditLPFeasible {d : ℕ} (S : ScoreMatrix d) (r : Fin d → ℝ) (t : ℝ) : Prop :=
  IsSimplex r ∧ (∀ k : Fin d, t ≤ icMargin S r k) ∧ (∀ k : Fin d, t ≤ welMargin S r k)

/-- **Theorem 3.4 (LP Characterization):** `(r, t)` is LP-feasible iff `r ∈ Δ_C` and `t ≤ λ_st(r)`. -/
theorem theorem_3_4_lp_feasible_iff {d : ℕ} [NeZero d] (S : ScoreMatrix d)
    (r : Fin d → ℝ) (t : ℝ) :
    IsAuditLPFeasible S r t ↔ IsSimplex r ∧ t ≤ lambdaST S r := by
  unfold IsAuditLPFeasible lambdaST lambdaIC lambdaWel
  simp only [le_min_iff, Finset.le_inf'_iff, Finset.mem_univ, true_implies]

/-- **Theorem 3.4 (LP Optimality):** `(r*, λ*_st)` is feasible and attains the maximum LP value. -/
theorem theorem_3_4_lp_optimum {d : ℕ} [NeZero d] (S : ScoreMatrix d) :
    IsAuditLPFeasible S (optAudit S) (optLambdaST S) ∧
    ∀ r t, IsAuditLPFeasible S r t → t ≤ optLambdaST S := by
  refine ⟨(theorem_3_4_lp_feasible_iff S (optAudit S) (optLambdaST S)).2
      ⟨optAudit_isSimplex S, le_rfl⟩, ?_⟩
  intro r t hfeas
  obtain ⟨hr, htle⟩ := (theorem_3_4_lp_feasible_iff S r t).1 hfeas
  exact le_trans htle (lambdaST_le_optLambdaST S hr)

/-! ## 3. Proposition 3.6: Perturbation Stability and Sample Complexity -/

/-- Entrywise sup-norm distance `‖S - S'‖_∞ := max_{i, j ∈ M} |S(i, j) - S'(i, j)|`. -/
def supDist {d : ℕ} (S S' : ScoreMatrix d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin (d + 1) × Fin (d + 1) => |S.val p.1 p.2 - S'.val p.1 p.2|)

lemma abs_entry_sub_le_supDist {d : ℕ} (S S' : ScoreMatrix d) (i j : Fin (d + 1)) :
    |S.val i j - S'.val i j| ≤ supDist S S' :=
  Finset.le_sup' (f := fun p : Fin (d + 1) × Fin (d + 1) => |S.val p.1 p.2 - S'.val p.1 p.2|)
    (Finset.mem_univ (i, j))

lemma supDist_nonneg {d : ℕ} (S S' : ScoreMatrix d) : 0 ≤ supDist S S' :=
  le_trans (abs_nonneg _) (abs_entry_sub_le_supDist S S' 0 0)

lemma supDist_symm {d : ℕ} (S S' : ScoreMatrix d) : supDist S S' = supDist S' S := by
  unfold supDist
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun p _ => abs_sub_comm _ _

/-- Eq. (8): Convex combination contraction `|S(j, r) - S'(j, r)| ≤ ‖S - S'‖_∞`. -/
lemma abs_auditScore_sub_le {d : ℕ} (S S' : ScoreMatrix d) (i : Fin (d + 1))
    {r : Fin d → ℝ} (hr : IsSimplex r) :
    |auditScore S i r - auditScore S' i r| ≤ supDist S S' := by
  have hrew : auditScore S i r - auditScore S' i r =
      ∑ k : Fin d, r k * (S.val i k.succ - S'.val i k.succ) := by
    unfold auditScore
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew]
  calc |∑ k : Fin d, r k * (S.val i k.succ - S'.val i k.succ)|
      ≤ ∑ k : Fin d, |r k * (S.val i k.succ - S'.val i k.succ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin d, r k * |S.val i k.succ - S'.val i k.succ| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (hr.1 k)]
    _ ≤ ∑ k : Fin d, r k * supDist S S' := by
        refine Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (abs_entry_sub_le_supDist S S' i k.succ) (hr.1 k)
    _ = supDist S S' := by rw [← Finset.sum_mul, hr.2, one_mul]

/-- Helper: `|inf' f - inf' g| ≤ C` if `∀ k, |f k - g k| ≤ C`. -/
lemma abs_inf'_sub_inf'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) (C : ℝ) (h : ∀ k ∈ s, |f k - g k| ≤ C) :
    |s.inf' hs f - s.inf' hs g| ≤ C := by
  rw [abs_le]
  constructor
  · obtain ⟨k, hk, hfk⟩ := Finset.exists_mem_eq_inf' hs f
    have hgk : s.inf' hs g ≤ g k := Finset.inf'_le g hk
    have hdiff := (abs_le.mp (h k hk)).1
    linarith
  · obtain ⟨k, hk, hgk⟩ := Finset.exists_mem_eq_inf' hs g
    have hfk : s.inf' hs f ≤ f k := Finset.inf'_le f hk
    have hdiff := (abs_le.mp (h k hk)).2
    linarith

lemma abs_icMargin_sub_le {d : ℕ} (S S' : ScoreMatrix d)
    {r : Fin d → ℝ} (hr : IsSimplex r) (k : Fin d) :
    |icMargin S r k - icMargin S' r k| ≤ 4 * supDist S S' := by
  have hrew : icMargin S r k - icMargin S' r k =
      (S.val 0 0 - S'.val 0 0) - (auditScore S 0 r - auditScore S' 0 r) -
      (S.val k.succ 0 - S'.val k.succ 0) + (auditScore S k.succ r - auditScore S' k.succ r) := by
    unfold icMargin; ring
  rw [hrew]
  have h1 := abs_entry_sub_le_supDist S S' 0 0
  have h2 := abs_auditScore_sub_le S S' 0 hr
  have h3 := abs_entry_sub_le_supDist S S' k.succ 0
  have h4 := abs_auditScore_sub_le S S' k.succ hr
  have htri : ∀ a b c e : ℝ, |a - b - c + e| ≤ |a| + |b| + |c| + |e| := by
    intro a b c e
    calc |a - b - c + e| ≤ |a - b - c| + |e| := abs_add_le _ _
      _ ≤ |a - b| + |c| + |e| := by linarith [abs_sub (a - b) c]
      _ ≤ |a| + |b| + |c| + |e| := by linarith [abs_sub a b]
  linarith [htri (S.val 0 0 - S'.val 0 0) (auditScore S 0 r - auditScore S' 0 r)
    (S.val k.succ 0 - S'.val k.succ 0) (auditScore S k.succ r - auditScore S' k.succ r)]

lemma abs_welMargin_sub_le {d : ℕ} (S S' : ScoreMatrix d)
    {r : Fin d → ℝ} (hr : IsSimplex r) (k : Fin d) :
    |welMargin S r k - welMargin S' r k| ≤ 4 * supDist S S' := by
  have hrew : welMargin S r k - welMargin S' r k =
      (S.val 0 0 - S'.val 0 0) - (auditScore S 0 r - auditScore S' 0 r) -
      (S.val k.succ k.succ - S'.val k.succ k.succ) +
      (auditScore S k.succ r - auditScore S' k.succ r) := by
    unfold welMargin; ring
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
  linarith [htri (S.val 0 0 - S'.val 0 0) (auditScore S 0 r - auditScore S' 0 r)
    (S.val k.succ k.succ - S'.val k.succ k.succ) (auditScore S k.succ r - auditScore S' k.succ r)]

/-- Lipschitz stability of `λ_ic`: `|λ_ic(r; S) - λ_ic(r; S')| ≤ 4 ‖S - S'‖_∞`. -/
theorem abs_lambdaIC_sub_le {d : ℕ} [NeZero d] (S S' : ScoreMatrix d)
    {r : Fin d → ℝ} (hr : IsSimplex r) :
    |lambdaIC S r - lambdaIC S' r| ≤ 4 * supDist S S' :=
  abs_inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _ _
    fun k _ => abs_icMargin_sub_le S S' hr k

/-- Lipschitz stability of `λ_wel`: `|λ_wel(r; S) - λ_wel(r; S')| ≤ 4 ‖S - S'‖_∞`. -/
theorem abs_lambdaWel_sub_le {d : ℕ} [NeZero d] (S S' : ScoreMatrix d)
    {r : Fin d → ℝ} (hr : IsSimplex r) :
    |lambdaWel S r - lambdaWel S' r| ≤ 4 * supDist S S' :=
  abs_inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _ _
    fun k _ => abs_welMargin_sub_le S S' hr k

/-- **Proposition 3.6 (Eq. 9):** `|λ_st(r; S) - λ_st(r; S')| ≤ 4 ‖S - S'‖_∞`. -/
theorem abs_lambdaST_sub_le {d : ℕ} [NeZero d] (S S' : ScoreMatrix d)
    {r : Fin d → ℝ} (hr : IsSimplex r) :
    |lambdaST S r - lambdaST S' r| ≤ 4 * supDist S S' := by
  unfold lambdaST
  rcases abs_le.mp (abs_lambdaIC_sub_le S S' hr) with ⟨hic1, hic2⟩
  rcases abs_le.mp (abs_lambdaWel_sub_le S S' hr) with ⟨hwel1, hwel2⟩
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    exact le_min (by linarith [min_le_left (lambdaIC S' r) (lambdaWel S' r)])
      (by linarith [min_le_right (lambdaIC S' r) (lambdaWel S' r)])
  · have hle : min (lambdaIC S r) (lambdaWel S r) - 4 * supDist S S' ≤
        min (lambdaIC S' r) (lambdaWel S' r) :=
      le_min (by linarith [min_le_left (lambdaIC S r) (lambdaWel S r)])
        (by linarith [min_le_right (lambdaIC S r) (lambdaWel S r)])
    linarith

/-- **Proposition 3.6 (Plug-in Suboptimality):**
If `r̄ ∈ Δ_C` maximizes `λ_st(·; S̄)`, then `λ_st(r̄; S) ≥ λ*_st(S) - 8 ‖S - S̄‖_∞`. -/
theorem proposition_3_6_plugin_suboptimality {d : ℕ} [NeZero d]
    (S SBar : ScoreMatrix d) {rBar : Fin d → ℝ} (hrBar : IsSimplex rBar)
    (hopt : ∀ r, IsSimplex r → lambdaST SBar r ≤ lambdaST SBar rBar) :
    optLambdaST S - 8 * supDist S SBar ≤ lambdaST S rBar := by
  have h1 := (abs_le.mp (abs_lambdaST_sub_le S SBar hrBar)).1
  have h2 := hopt (optAudit S) (optAudit_isSimplex S)
  have h3 := (abs_le.mp (abs_lambdaST_sub_le S SBar (optAudit_isSimplex S))).2
  unfold optLambdaST
  linarith

/-- **Proposition 3.6 (Sample-Size Threshold Algebra):**
If `m ≥ 32 B² ε⁻² log(2(d+1)² / δ)`, then the Hoeffding radius `η = B √(log(2(d+1)²/δ)/(2m))`
satisfies `8 η ≤ ε`. -/
theorem proposition_3_6_sample_threshold {B ε δ m : ℝ} (d : ℕ)
    (hB : 0 < B) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 0 < m)
    (hsample : 32 * B ^ 2 / ε ^ 2 * Real.log (2 * ((d + 1 : ℕ) : ℝ) ^ 2 / δ) ≤ m) :
    8 * (B * Real.sqrt (Real.log (2 * ((d + 1 : ℕ) : ℝ) ^ 2 / δ) / (2 * m))) ≤ ε := by
  set L := Real.log (2 * ((d + 1 : ℕ) : ℝ) ^ 2 / δ)
  have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
  have harg : 1 ≤ 2 * ((d + 1 : ℕ) : ℝ) ^ 2 / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  have hL : 0 ≤ L := Real.log_nonneg harg
  have hsq : L / (2 * m) ≤ (ε / (8 * B)) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : 32 * B ^ 2 * L ≤ m * ε ^ 2 := by
      have := mul_le_mul_of_nonneg_right hsample (sq_nonneg ε)
      have hsimp : 32 * B ^ 2 / ε ^ 2 * L * ε ^ 2 = 32 * B ^ 2 * L := by
        field_simp [ne_of_gt hε]
      linarith
    have hkey : (ε / (8 * B)) ^ 2 * (2 * m) = m * ε ^ 2 / (32 * B ^ 2) := by
      field_simp [ne_of_gt hB]
      ring
    rw [hkey, le_div_iff₀ (by positivity)]
    linarith
  have hsqrt : Real.sqrt (L / (2 * m)) ≤ ε / (8 * B) := by
    calc Real.sqrt (L / (2 * m))
        ≤ Real.sqrt ((ε / (8 * B)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ε / (8 * B) := Real.sqrt_sq (by positivity)
  calc 8 * (B * Real.sqrt (L / (2 * m)))
      ≤ 8 * (B * (ε / (8 * B))) := by gcongr
    _ = ε := by field_simp [ne_of_gt hB]

end Speakeasy
