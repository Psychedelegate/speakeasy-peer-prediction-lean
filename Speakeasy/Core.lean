import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Speakeasy: Auditing Cheap Signals in Peer Prediction — Core Model

Formalizes the core game-theoretic model and fixed-audit characterizations of
Fang-Yi Yu and Yuang Zhang, *"Speakeasy: Auditing Cheap Signals in Peer Prediction"*
(NeurIPS 2026, arXiv:2612.31719v1, Dec 2026):

- Finite source set `M = Fin (d + 1)` (truthful source `0`, cheap sources `k.succ`).
- Symmetric positive semidefinite (PSD) expected score matrices `ScoreMatrix d`.
- **Definition 3.1** (Speakeasy game): pure and mixed payoffs, bilinear extension, agent welfare.
- **Definition 3.2**: truthful (strict BNE), welfare-dominant, and strongly truthful audits.
- **Eqs. (2)–(4)**: incentive tolerance `λ_ic(r)`, welfare tolerance `λ_wel(r)`,
  strongly-truthful tolerance `λ_st(r)`, and no-audit baselines `λ_ic^base`, `λ_st^base`.
- **Lemma 3.3** (Fixed-audit characterization): exact iff conditions for strict BNE,
  welfare dominance (with quantitative gap `(2 - p 0 - q 0) * (λ_wel(r) - λ)`),
  positive truthful welfare, and strong truthfulness.
- **Corollary 3.5** (No-audit baseline): exact iff characterizations when `r = 0`.
-/

open Finset BigOperators

namespace Speakeasy

/-! ## 1. Simplices, Basis Vectors, and Cheap-Source Embedding -/

/-- A probability distribution on `Fin n`: nonnegative entries summing to `1`. -/
def IsSimplex {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1)

/-- Standard basis vector `e_i` on `Fin n`. -/
def basisVec {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then 1 else 0

/-- The truthful pure strategy `e_0` on `Fin (d + 1)`. -/
def e0 {d : ℕ} : Fin (d + 1) → ℝ := basisVec 0

/-- Embed a distribution `r` over cheap sources `Fin d` into `Fin (d + 1)`
by placing zero weight on the truthful source `0`. -/
def embedCheap {d : ℕ} (r : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cases 0 r

lemma basisVec_self {n : ℕ} (i : Fin n) : basisVec i i = 1 := by
  simp [basisVec]

lemma basisVec_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : basisVec i j = 0 := by
  simp [basisVec, h]

lemma isSimplex_basisVec {n : ℕ} (i : Fin n) : IsSimplex (basisVec i) := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold basisVec; split_ifs <;> norm_num
  · simp [basisVec]

lemma isSimplex_e0 {d : ℕ} : IsSimplex (e0 (d := d)) :=
  isSimplex_basisVec 0

lemma embedCheap_zero {d : ℕ} (r : Fin d → ℝ) : embedCheap r 0 = 0 := rfl

lemma embedCheap_succ {d : ℕ} (r : Fin d → ℝ) (k : Fin d) : embedCheap r k.succ = r k := rfl

lemma isSimplex_embedCheap {d : ℕ} {r : Fin d → ℝ} (hr : IsSimplex r) :
    IsSimplex (embedCheap r) := by
  refine ⟨fun i => ?_, ?_⟩
  · refine Fin.cases ?_ (fun k => hr.1 k) i
    simp [embedCheap]
  · rw [Fin.sum_univ_succ]
    simp [embedCheap, hr.2]

lemma embedCheap_ne_e0 {d : ℕ} (r : Fin d → ℝ) : embedCheap r ≠ e0 := by
  intro h
  have h0 : embedCheap r 0 = e0 0 := congrFun h 0
  simp [embedCheap, e0, basisVec] at h0

lemma simplex_le_one {n : ℕ} {p : Fin n → ℝ} (hp : IsSimplex p) (i : Fin n) : p i ≤ 1 := by
  have hsum : p i ≤ ∑ j, p j :=
    Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  linarith [hp.2]

lemma simplex_eq_e0_iff {d : ℕ} {p : Fin (d + 1) → ℝ} (hp : IsSimplex p) :
    p = e0 ↔ p 0 = 1 := by
  constructor
  · intro h; simp [h, e0, basisVec]
  · intro h0
    have hrest : ∑ k : Fin d, p k.succ = 0 := by
      have hs := hp.2
      rw [Fin.sum_univ_succ] at hs
      linarith
    have hzero : ∀ k : Fin d, p k.succ = 0 := by
      intro k
      have hle : p k.succ ≤ ∑ j : Fin d, p j.succ :=
        Finset.single_le_sum (fun j _ => hp.1 j.succ) (Finset.mem_univ k)
      linarith [hp.1 k.succ]
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [e0, basisVec, h0]
    · simp [e0, basisVec, hzero k]

lemma simplex_p0_lt_one_of_ne_e0 {d : ℕ} {p : Fin (d + 1) → ℝ}
    (hp : IsSimplex p) (hne : p ≠ e0) : p 0 < 1 := by
  have hle : p 0 ≤ 1 := simplex_le_one hp 0
  have hne1 : p 0 ≠ 1 := fun h => hne ((simplex_eq_e0_iff hp).2 h)
  exact lt_of_le_of_ne hle hne1

lemma simplex_sum_succ {d : ℕ} {p : Fin (d + 1) → ℝ} (hp : IsSimplex p) :
    ∑ k : Fin d, p k.succ = 1 - p 0 := by
  have hs := hp.2
  rw [Fin.sum_univ_succ] at hs
  linarith

/-! ## 2. Symmetric PSD Expected Score Matrices -/

/-- Expected score matrix `S` on `M = Fin (d + 1)`, assumed symmetric and PSD
(Section 2 of Yu & Zhang, 2026). -/
structure ScoreMatrix (d : ℕ) where
  val : Fin (d + 1) → Fin (d + 1) → ℝ
  symm : ∀ i j, val i j = val j i
  psd : ∀ x : Fin (d + 1) → ℝ, 0 ≤ ∑ i, ∑ j, x i * val i j * x j

/-- Bilinear form `xᵀ S y`. -/
def quadForm {d : ℕ} (S : ScoreMatrix d) (x y : Fin (d + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * S.val i j * y j

/-- Expected audit score `S(i, r) = ∑_{k ∈ C} r_k S(i, k)`. -/
def auditScore {d : ℕ} (S : ScoreMatrix d) (i : Fin (d + 1)) (r : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, r k * S.val i k.succ

lemma auditScore_zero {d : ℕ} (S : ScoreMatrix d) (i : Fin (d + 1)) :
    auditScore S i 0 = 0 := by
  simp [auditScore]

lemma quadForm_symm {d : ℕ} (S : ScoreMatrix d) (x y : Fin (d + 1) → ℝ) :
    quadForm S x y = quadForm S y x := by
  unfold quadForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [S.symm i j]
  ring

lemma quadForm_self_nonneg {d : ℕ} (S : ScoreMatrix d) (x : Fin (d + 1) → ℝ) :
    0 ≤ quadForm S x x :=
  S.psd x

lemma quadForm_basisVec {d : ℕ} (S : ScoreMatrix d) (i j : Fin (d + 1)) :
    quadForm S (basisVec i) (basisVec j) = S.val i j := by
  unfold quadForm basisVec
  simp

lemma quadForm_basisVec_embedCheap {d : ℕ} (S : ScoreMatrix d)
    (i : Fin (d + 1)) (r : Fin d → ℝ) :
    quadForm S (basisVec i) (embedCheap r) = auditScore S i r := by
  unfold quadForm basisVec auditScore
  simp [Fin.sum_univ_succ, embedCheap]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma quadForm_embedCheap_self {d : ℕ} (S : ScoreMatrix d) (r : Fin d → ℝ) :
    quadForm S (embedCheap r) (embedCheap r) =
      ∑ k : Fin d, r k * auditScore S k.succ r := by
  unfold quadForm auditScore
  rw [Fin.sum_univ_succ]
  simp only [embedCheap_zero, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [embedCheap_zero, mul_zero, zero_add, embedCheap_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma diag_nonneg {d : ℕ} (S : ScoreMatrix d) (i : Fin (d + 1)) :
    0 ≤ S.val i i := by
  have h := S.psd (basisVec i)
  have hq := quadForm_basisVec S i i
  unfold quadForm at hq
  linarith

lemma pair_psd_ineq {d : ℕ} (S : ScoreMatrix d) (i j : Fin (d + 1)) :
    2 * S.val i j ≤ S.val i i + S.val j j := by
  have h := S.psd (fun k => basisVec i k - basisVec j k)
  have hexp :
      (∑ a, ∑ b, (basisVec i a - basisVec j a) * S.val a b * (basisVec i b - basisVec j b)) =
        S.val i i + S.val j j - 2 * S.val i j := by
    have hsplit : ∀ a b,
        (basisVec i a - basisVec j a) * S.val a b * (basisVec i b - basisVec j b) =
          basisVec i a * S.val a b * basisVec i b - basisVec i a * S.val a b * basisVec j b -
          basisVec j a * S.val a b * basisVec i b + basisVec j a * S.val a b * basisVec j b := by
      intro a b; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hii := quadForm_basisVec S i i
    have hij := quadForm_basisVec S i j
    have hji := quadForm_basisVec S j i
    have hjj := quadForm_basisVec S j j
    unfold quadForm at hii hij hji hjj
    rw [hii, hij, hji, hjj, S.symm j i]
    ring
  linarith

lemma cauchy_schwarz {d : ℕ} (S : ScoreMatrix d) (i j : Fin (d + 1)) :
    (S.val i j) ^ 2 ≤ S.val i i * S.val j j := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * S.val i i + 2 * t * S.val i j + S.val j j := by
    intro t
    have h := S.psd (fun k => t * basisVec i k + basisVec j k)
    have hexp :
        (∑ a, ∑ b, (t * basisVec i a + basisVec j a) * S.val a b *
          (t * basisVec i b + basisVec j b)) =
          t ^ 2 * S.val i i + 2 * t * S.val i j + S.val j j := by
      have hsplit : ∀ a b,
          (t * basisVec i a + basisVec j a) * S.val a b * (t * basisVec i b + basisVec j b) =
            t ^ 2 * (basisVec i a * S.val a b * basisVec i b) +
            t * (basisVec i a * S.val a b * basisVec j b) +
            t * (basisVec j a * S.val a b * basisVec i b) +
            basisVec j a * S.val a b * basisVec j b := by
        intro a b; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hii := quadForm_basisVec S i i
      have hij := quadForm_basisVec S i j
      have hji := quadForm_basisVec S j i
      have hjj := quadForm_basisVec S j j
      unfold quadForm at hii hij hji hjj
      rw [hii, hij, hji, hjj, S.symm j i]
      ring
    linarith
  by_cases hi : S.val i i = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * S.val i j + S.val j j := by
      intro t; have := hquad t; rw [hi] at this; linarith
    have hij0 : S.val i j = 0 := by
      by_contra hne
      have h1 := hlin (-(S.val j j + 1) / (2 * S.val i j))
      have h2 : 2 * (-(S.val j j + 1) / (2 * S.val i j)) * S.val i j = -(S.val j j + 1) := by
        field_simp [hne]
      linarith
    rw [hij0, hi]; norm_num
  · have hipos : 0 < S.val i i := lt_of_le_of_ne (diag_nonneg S i) (Ne.symm hi)
    have hmin := hquad (-(S.val i j) / S.val i i)
    have hsimp : (-(S.val i j) / S.val i i) ^ 2 * S.val i i +
        2 * (-(S.val i j) / S.val i i) * S.val i j + S.val j j =
        (S.val i i * S.val j j - (S.val i j) ^ 2) / S.val i i := by
      field_simp [ne_of_gt hipos]
      ring
    rw [hsimp] at hmin
    have hnum : 0 ≤ S.val i i * S.val j j - (S.val i j) ^ 2 := by
      have := mul_nonneg hmin (le_of_lt hipos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hipos)] at this
    linarith

/-- PSD Jensen inequality on cheap sources: for any `r ∈ Δ_C`,
`∑_k r_k S(k, k) ≥ rᵀ S r = ∑_k r_k S(k, r)`. -/
lemma jensen_audit {d : ℕ} (S : ScoreMatrix d) {r : Fin d → ℝ} (hr : IsSimplex r) :
    ∑ k : Fin d, r k * auditScore S k.succ r ≤ ∑ k : Fin d, r k * S.val k.succ k.succ := by
  have hterm : ∀ k : Fin d,
      0 ≤ S.val k.succ k.succ - 2 * auditScore S k.succ r +
        quadForm S (embedCheap r) (embedCheap r) := by
    intro k
    have h := S.psd (fun a => basisVec k.succ a - embedCheap r a)
    have hexp :
        (∑ a, ∑ b, (basisVec k.succ a - embedCheap r a) * S.val a b *
          (basisVec k.succ b - embedCheap r b)) =
          S.val k.succ k.succ - 2 * auditScore S k.succ r +
            quadForm S (embedCheap r) (embedCheap r) := by
      have hsplit : ∀ a b,
          (basisVec k.succ a - embedCheap r a) * S.val a b *
            (basisVec k.succ b - embedCheap r b) =
            basisVec k.succ a * S.val a b * basisVec k.succ b -
            basisVec k.succ a * S.val a b * embedCheap r b -
            embedCheap r a * S.val a b * basisVec k.succ b +
            embedCheap r a * S.val a b * embedCheap r b := by
        intro a b; ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 := quadForm_basisVec S k.succ k.succ
      have h2 := quadForm_basisVec_embedCheap S k.succ r
      have h3 : quadForm S (embedCheap r) (basisVec k.succ) = auditScore S k.succ r := by
        rw [quadForm_symm, quadForm_basisVec_embedCheap]
      unfold quadForm at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      ring
    linarith
  have hsum : 0 ≤ ∑ k : Fin d, r k *
      (S.val k.succ k.succ - 2 * auditScore S k.succ r +
        quadForm S (embedCheap r) (embedCheap r)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hr.1 k) (hterm k)
  have hexpand :
      (∑ k : Fin d, r k *
        (S.val k.succ k.succ - 2 * auditScore S k.succ r +
          quadForm S (embedCheap r) (embedCheap r))) =
        (∑ k : Fin d, r k * S.val k.succ k.succ) -
        2 * (∑ k : Fin d, r k * auditScore S k.succ r) +
        (∑ k : Fin d, r k) * quadForm S (embedCheap r) (embedCheap r) := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul]
    have h2 : (∑ k : Fin d, r k * (2 * auditScore S k.succ r)) =
        2 * ∑ k : Fin d, r k * auditScore S k.succ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h2]
  rw [hexpand, hr.2, one_mul, quadForm_embedCheap_self] at hsum
  linarith

/-! ## 3. Definition 3.1: The Speakeasy Game -/

/-- Alice's expected pure-profile payoff `U_A^λ(i, j; r) = S(i, j) - S(i, r) - λ 1[i = 0]`. -/
def payoffA {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j : Fin (d + 1)) : ℝ :=
  S.val i j - auditScore S i r - if i = 0 then lam else 0

/-- Bob's expected pure-profile payoff `U_B^λ(i, j; r) = S(i, j) - S(j, r) - λ 1[j = 0]`. -/
def payoffB {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j : Fin (d + 1)) : ℝ :=
  S.val i j - auditScore S j r - if j = 0 then lam else 0

/-- Pure-profile agent welfare `W^λ(i, j; r) = U_A^λ(i, j; r) + U_B^λ(i, j; r)`. -/
def pureWelfare {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j : Fin (d + 1)) : ℝ :=
  payoffA S lam r i j + payoffB S lam r i j

/-- Bilinear extension of Alice's payoff to mixed profiles `(p, q)`. -/
def mixedPayoffA {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (p q : Fin (d + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * q j * payoffA S lam r i j

/-- Bilinear extension of Bob's payoff to mixed profiles `(p, q)`. -/
def mixedPayoffB {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (p q : Fin (d + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * q j * payoffB S lam r i j

/-- Mixed-profile agent welfare `W^λ(p, q; r) = U_A^λ(p, q; r) + U_B^λ(p, q; r)`. -/
def mixedWelfare {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (p q : Fin (d + 1) → ℝ) : ℝ :=
  mixedPayoffA S lam r p q + mixedPayoffB S lam r p q

lemma payoffB_eq_payoffA_swap {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j : Fin (d + 1)) :
    payoffB S lam r i j = payoffA S lam r j i := by
  unfold payoffA payoffB
  rw [S.symm i j]

lemma mixedPayoffB_eq_mixedPayoffA_swap {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (p q : Fin (d + 1) → ℝ) :
    mixedPayoffB S lam r p q = mixedPayoffA S lam r q p := by
  unfold mixedPayoffA mixedPayoffB
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [payoffB_eq_payoffA_swap]
  ring

lemma mixedWelfare_eq_sum {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (p q : Fin (d + 1) → ℝ) :
    mixedWelfare S lam r p q = ∑ i, ∑ j, p i * q j * pureWelfare S lam r i j := by
  unfold mixedWelfare mixedPayoffA mixedPayoffB pureWelfare
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma mixedPayoffA_basis {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j : Fin (d + 1)) :
    mixedPayoffA S lam r (basisVec i) (basisVec j) = payoffA S lam r i j := by
  unfold mixedPayoffA basisVec
  simp

lemma mixedPayoffB_basis {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j : Fin (d + 1)) :
    mixedPayoffB S lam r (basisVec i) (basisVec j) = payoffB S lam r i j := by
  rw [mixedPayoffB_eq_mixedPayoffA_swap, mixedPayoffA_basis, payoffB_eq_payoffA_swap]

lemma mixedWelfare_basis {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j : Fin (d + 1)) :
    mixedWelfare S lam r (basisVec i) (basisVec j) = pureWelfare S lam r i j := by
  unfold mixedWelfare pureWelfare
  rw [mixedPayoffA_basis, mixedPayoffB_basis]

lemma mixedPayoffA_right_e0 {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (p : Fin (d + 1) → ℝ) :
    mixedPayoffA S lam r p e0 = ∑ i, p i * payoffA S lam r i 0 := by
  unfold mixedPayoffA e0 basisVec
  simp

lemma pureWelfare_truth {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) :
    pureWelfare S lam r 0 0 = 2 * (S.val 0 0 - auditScore S 0 r - lam) := by
  unfold pureWelfare payoffA payoffB
  simp
  ring

lemma mixedWelfare_truth {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) :
    mixedWelfare S lam r e0 e0 = 2 * (S.val 0 0 - auditScore S 0 r - lam) := by
  unfold e0
  rw [mixedWelfare_basis, pureWelfare_truth]

/-- When both agents play the audit distribution `r` independently, total welfare is `0`. -/
lemma mixedWelfare_self_audit {d : ℕ} (S : ScoreMatrix d) (lam : ℝ)
    {r : Fin d → ℝ} (hr : IsSimplex r) :
    mixedWelfare S lam r (embedCheap r) (embedCheap r) = 0 := by
  rw [mixedWelfare_eq_sum]
  have h1 : (∑ i, ∑ j, embedCheap r i * embedCheap r j * pureWelfare S lam r i j) =
      ∑ k : Fin d, ∑ l : Fin d, r k * r l *
        (2 * S.val k.succ l.succ - auditScore S k.succ r - auditScore S l.succ r) := by
    rw [Fin.sum_univ_succ]
    simp only [embedCheap_zero, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [embedCheap_zero, mul_zero, zero_mul, zero_add, embedCheap_succ]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold pureWelfare payoffA payoffB
    simp only [Fin.succ_ne_zero, ↓reduceIte, sub_zero]
    ring
  rw [h1]
  have hsplit :
      (∑ k : Fin d, ∑ l : Fin d, r k * r l *
        (2 * S.val k.succ l.succ - auditScore S k.succ r - auditScore S l.succ r)) =
        2 * (∑ k : Fin d, r k * auditScore S k.succ r) -
        (∑ k : Fin d, r k * auditScore S k.succ r) * (∑ l : Fin d, r l) -
        (∑ k : Fin d, r k) * (∑ l : Fin d, r l * auditScore S l.succ r) := by
    have hA : (∑ k : Fin d, ∑ l : Fin d, r k * r l * (2 * S.val k.succ l.succ)) =
        2 * ∑ k : Fin d, r k * auditScore S k.succ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold auditScore
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hB : (∑ k : Fin d, ∑ l : Fin d, r k * r l * auditScore S k.succ r) =
        (∑ k : Fin d, r k * auditScore S k.succ r) * (∑ l : Fin d, r l) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hC : (∑ k : Fin d, ∑ l : Fin d, r k * r l * auditScore S l.succ r) =
        (∑ k : Fin d, r k) * (∑ l : Fin d, r l * auditScore S l.succ r) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hsub : ∀ k l : Fin d,
        r k * r l * (2 * S.val k.succ l.succ - auditScore S k.succ r - auditScore S l.succ r) =
          r k * r l * (2 * S.val k.succ l.succ) -
          r k * r l * auditScore S k.succ r -
          r k * r l * auditScore S l.succ r := by
      intro k l; ring
    simp_rw [hsub, Finset.sum_sub_distrib]
    rw [hA, hB, hC]
  rw [hsplit, hr.2]
  ring

/-! ## 4. Definition 3.2 & Tolerance Functions (Eqs. 2–4) -/

/-- A profile `(p, q)` is a strict Bayes–Nash equilibrium (BNE) of the Speakeasy subgame. -/
def IsStrictBNE {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (p q : Fin (d + 1) → ℝ) : Prop :=
  (∀ p', IsSimplex p' → p' ≠ p → mixedPayoffA S lam r p' q < mixedPayoffA S lam r p q) ∧
  (∀ q', IsSimplex q' → q' ≠ q → mixedPayoffB S lam r p q' < mixedPayoffB S lam r p q)

/-- Definition 3.2 (1): `r` is truthful if `(e_0, e_0)` is a strict BNE. -/
def IsTruthful {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) : Prop :=
  IsStrictBNE S lam r e0 e0

/-- Definition 3.2 (2): `r` is welfare-dominant if truthful welfare is strictly positive
and strictly exceeds the welfare of every other mixed profile. -/
def IsWelfareDominant {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) : Prop :=
  0 < mixedWelfare S lam r e0 e0 ∧
  ∀ p q, IsSimplex p → IsSimplex q → (p ≠ e0 ∨ q ≠ e0) →
    mixedWelfare S lam r p q < mixedWelfare S lam r e0 e0

/-- Definition 3.2 (3): `r` is strongly truthful if it is both truthful and welfare-dominant. -/
def IsStronglyTruthful {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) : Prop :=
  IsTruthful S lam r ∧ IsWelfareDominant S lam r

/-- Per-source incentive margin `λ_ic^i(r) = S(0, 0) - S(0, r) - S(i, 0) + S(i, r)`. -/
def icMargin {d : ℕ} (S : ScoreMatrix d) (r : Fin d → ℝ) (k : Fin d) : ℝ :=
  S.val 0 0 - auditScore S 0 r - S.val k.succ 0 + auditScore S k.succ r

/-- Per-source welfare margin `λ_wel^i(r) = S(0, 0) - S(0, r) - S(i, i) + S(i, r)`. -/
def welMargin {d : ℕ} (S : ScoreMatrix d) (r : Fin d → ℝ) (k : Fin d) : ℝ :=
  S.val 0 0 - auditScore S 0 r - S.val k.succ k.succ + auditScore S k.succ r

/-- Incentive tolerance `λ_ic(r) = min_{i ∈ C} λ_ic^i(r)` (Eq. 2). -/
def lambdaIC {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (icMargin S r)

/-- Welfare tolerance `λ_wel(r) = min_{i ∈ C} λ_wel^i(r)` (Eq. 3). -/
def lambdaWel {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (welMargin S r)

/-- Strongly-truthful tolerance `λ_st(r) = min(λ_ic(r), λ_wel(r))`. -/
def lambdaST {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) : ℝ :=
  min (lambdaIC S r) (lambdaWel S r)

/-- No-audit baseline incentive tolerance `λ_ic^base = min_{i ∈ C} (S(0, 0) - S(i, 0))` (Eq. 4). -/
def lambdaICBase {d : ℕ} [NeZero d] (S : ScoreMatrix d) : ℝ :=
  lambdaIC S 0

/-- No-audit baseline welfare tolerance `λ_wel^base = min_{i ∈ C} (S(0, 0) - S(i, i))`. -/
def lambdaWelBase {d : ℕ} [NeZero d] (S : ScoreMatrix d) : ℝ :=
  lambdaWel S 0

/-- No-audit baseline strongly-truthful tolerance `λ_st^base` (Eq. 4). -/
def lambdaSTBase {d : ℕ} [NeZero d] (S : ScoreMatrix d) : ℝ :=
  lambdaST S 0

lemma icMargin_zero {d : ℕ} (S : ScoreMatrix d) (k : Fin d) :
    icMargin S 0 k = S.val 0 0 - S.val k.succ 0 := by
  simp [icMargin, auditScore]

lemma welMargin_zero {d : ℕ} (S : ScoreMatrix d) (k : Fin d) :
    welMargin S 0 k = S.val 0 0 - S.val k.succ k.succ := by
  simp [welMargin, auditScore]

lemma lambdaIC_le {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) (k : Fin d) :
    lambdaIC S r ≤ icMargin S r k :=
  Finset.inf'_le _ (Finset.mem_univ k)

lemma lambdaWel_le {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) (k : Fin d) :
    lambdaWel S r ≤ welMargin S r k :=
  Finset.inf'_le _ (Finset.mem_univ k)

lemma lt_lambdaIC_iff {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) (lam : ℝ) :
    lam < lambdaIC S r ↔ ∀ k : Fin d, lam < icMargin S r k := by
  simp [lambdaIC, Finset.lt_inf'_iff]

lemma lt_lambdaWel_iff {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) (lam : ℝ) :
    lam < lambdaWel S r ↔ ∀ k : Fin d, lam < welMargin S r k := by
  simp [lambdaWel, Finset.lt_inf'_iff]

lemma exists_icMargin_eq_lambdaIC {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) :
    ∃ k : Fin d, icMargin S r k = lambdaIC S r := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (icMargin S r)
  exact ⟨k, hk.symm⟩

lemma exists_welMargin_eq_lambdaWel {d : ℕ} [NeZero d] (S : ScoreMatrix d) (r : Fin d → ℝ) :
    ∃ k : Fin d, welMargin S r k = lambdaWel S r := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (welMargin S r)
  exact ⟨k, hk.symm⟩

/-! ## 5. Lemma 3.3 (Fixed-Audit Characterization) -/

/-- Alice's pure-deviation gain from truth over cheap source `k` against a truthful peer. -/
lemma payoffA_truth_sub_cheap {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) (k : Fin d) :
    payoffA S lam r 0 0 - payoffA S lam r k.succ 0 = icMargin S r k - lam := by
  unfold payoffA icMargin
  simp [Fin.succ_ne_zero]
  ring

/-- Quantitative IC gap against a truthful peer:
`U_A^λ(e_0, e_0; r) - U_A^λ(p, e_0; r) ≥ (1 - p_0) * (λ_ic(r) - λ)`. -/
lemma payoffA_truth_gap {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    {p : Fin (d + 1) → ℝ} (hp : IsSimplex p) :
    (1 - p 0) * (lambdaIC S r - lam) ≤
      mixedPayoffA S lam r e0 e0 - mixedPayoffA S lam r p e0 := by
  have h0 : mixedPayoffA S lam r e0 e0 = payoffA S lam r 0 0 := mixedPayoffA_basis S lam r 0 0
  rw [h0, mixedPayoffA_right_e0]
  have h1 : payoffA S lam r 0 0 - ∑ i, p i * payoffA S lam r i 0 =
      ∑ k : Fin d, p k.succ * (payoffA S lam r 0 0 - payoffA S lam r k.succ 0) := by
    have hsum : payoffA S lam r 0 0 = ∑ i, p i * payoffA S lam r 0 0 := by
      rw [← Finset.sum_mul, hp.2, one_mul]
    conv_lhs => rw [hsum]
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ]
    simp only [sub_self, zero_add]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  have h2 : ∑ k : Fin d, p k.succ * (lambdaIC S r - lam) ≤
      ∑ k : Fin d, p k.succ * (payoffA S lam r 0 0 - payoffA S lam r k.succ 0) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [payoffA_truth_sub_cheap]
    exact mul_le_mul_of_nonneg_left (by linarith [lambdaIC_le S r k]) (hp.1 k.succ)
  rw [← Finset.sum_mul, simplex_sum_succ hp] at h2
  exact h2

/-- **Lemma 3.3 (Part 1 — Strict BNE characterization):**
For any symmetric PSD `S` and audit `r` (in fact any vector `r`), `(e_0, e_0)` is a strict BNE
if and only if `λ < λ_ic(r)`. -/
theorem lemma_3_3_truthful_iff {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) :
    IsTruthful S lam r ↔ lam < lambdaIC S r := by
  constructor
  · intro h
    rw [lt_lambdaIC_iff]
    intro k
    have hne : basisVec k.succ ≠ (e0 (d := d)) := by
      intro heq
      have h0 := congrFun heq 0
      simp [e0, basisVec] at h0
      exact Fin.succ_ne_zero k h0.symm
    have hlt := h.1 (basisVec k.succ) (isSimplex_basisVec k.succ) hne
    unfold e0 at hlt
    rw [mixedPayoffA_basis, mixedPayoffA_basis] at hlt
    have hdiff := payoffA_truth_sub_cheap S lam r k
    linarith
  · intro hlt
    have hA : ∀ p', IsSimplex p' → p' ≠ e0 →
        mixedPayoffA S lam r p' e0 < mixedPayoffA S lam r e0 e0 := by
      intro p' hp' hne
      have hp0 : 0 < 1 - p' 0 := by linarith [simplex_p0_lt_one_of_ne_e0 hp' hne]
      have hgap := payoffA_truth_gap S lam r hp'
      have hpos : 0 < (1 - p' 0) * (lambdaIC S r - lam) := mul_pos hp0 (by linarith)
      linarith
    refine ⟨hA, fun q' hq' hne => ?_⟩
    rw [mixedPayoffB_eq_mixedPayoffA_swap, mixedPayoffB_eq_mixedPayoffA_swap]
    exact hA q' hq' hne

/-- Diagonal welfare difference `W^λ(e_0, e_0; r) - W^λ(e_k, e_k; r) = 2 (λ_wel^k(r) - λ)`. -/
lemma pureWelfare_diag_sub {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ) (k : Fin d) :
    pureWelfare S lam r 0 0 - pureWelfare S lam r k.succ k.succ =
      2 * (welMargin S r k - lam) := by
  unfold pureWelfare payoffA payoffB welMargin
  simp [Fin.succ_ne_zero]
  ring

/-- PSD diagonal dominance for pure welfare:
`2 W^λ(i, j; r) ≤ W^λ(i, i; r) + W^λ(j, j; r)`. -/
lemma pureWelfare_le_diag_avg {d : ℕ} (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    (i j : Fin (d + 1)) :
    2 * pureWelfare S lam r i j ≤ pureWelfare S lam r i i + pureWelfare S lam r j j := by
  have hpsd := pair_psd_ineq S i j
  unfold pureWelfare payoffA payoffB
  linarith

/-- **Lemma 3.3 (Quantitative welfare gap):**
For any symmetric PSD `S`, any `r`, and any mixed profile `(p, q) ∈ Δ_M × Δ_M`,
`W^λ(e_0, e_0; r) - W^λ(p, q; r) ≥ (2 - p_0 - q_0) * (λ_wel(r) - λ)`. -/
theorem lemma_3_3_welfare_gap {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ) (r : Fin d → ℝ)
    {p q : Fin (d + 1) → ℝ} (hp : IsSimplex p) (hq : IsSimplex q) :
    (2 - p 0 - q 0) * (lambdaWel S r - lam) ≤
      mixedWelfare S lam r e0 e0 - mixedWelfare S lam r p q := by
  have htruth : mixedWelfare S lam r e0 e0 = pureWelfare S lam r 0 0 := by
    unfold e0; exact mixedWelfare_basis S lam r 0 0
  rw [htruth, mixedWelfare_eq_sum]
  have hstep1 :
      (∑ i, ∑ j, p i * q j * pureWelfare S lam r i j) ≤
        (1 / 2 : ℝ) * ∑ i, (p i + q i) * pureWelfare S lam r i i := by
    have hpair :
        (∑ i, ∑ j, p i * q j * pureWelfare S lam r i j) ≤
          ∑ i, ∑ j, p i * q j * ((1 / 2 : ℝ) * (pureWelfare S lam r i i + pureWelfare S lam r j j)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hij := pureWelfare_le_diag_avg S lam r i j
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hp.1 i) (hq.1 j))
    have hsimp :
        (∑ i, ∑ j, p i * q j *
          ((1 / 2 : ℝ) * (pureWelfare S lam r i i + pureWelfare S lam r j j))) =
          (1 / 2 : ℝ) * ∑ i, (p i + q i) * pureWelfare S lam r i i := by
      have hA : (∑ i, ∑ j, p i * q j * ((1 / 2 : ℝ) * pureWelfare S lam r i i)) =
          (1 / 2 : ℝ) * ∑ i, p i * pureWelfare S lam r i i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : (∑ j, p i * q j * ((1 / 2 : ℝ) * pureWelfare S lam r i i)) =
            (∑ j, q j) * ((1 / 2 : ℝ) * (p i * pureWelfare S lam r i i)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hq.2, one_mul]
      have hB : (∑ i, ∑ j, p i * q j * ((1 / 2 : ℝ) * pureWelfare S lam r j j)) =
          (1 / 2 : ℝ) * ∑ j, q j * pureWelfare S lam r j j := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (∑ i, p i * q j * ((1 / 2 : ℝ) * pureWelfare S lam r j j)) =
            (∑ i, p i) * ((1 / 2 : ℝ) * (q j * pureWelfare S lam r j j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hp.2, one_mul]
      have hsplit : ∀ i j,
          p i * q j * ((1 / 2 : ℝ) * (pureWelfare S lam r i i + pureWelfare S lam r j j)) =
            p i * q j * ((1 / 2 : ℝ) * pureWelfare S lam r i i) +
            p i * q j * ((1 / 2 : ℝ) * pureWelfare S lam r j j) := by
        intro i j; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [hA, hB, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hstep2 :
      pureWelfare S lam r 0 0 - (1 / 2 : ℝ) * ∑ i, (p i + q i) * pureWelfare S lam r i i =
        (1 / 2 : ℝ) * ∑ k : Fin d, (p k.succ + q k.succ) *
          (pureWelfare S lam r 0 0 - pureWelfare S lam r k.succ k.succ) := by
    have hsum : pureWelfare S lam r 0 0 =
        (1 / 2 : ℝ) * ∑ i, (p i + q i) * pureWelfare S lam r 0 0 := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hp.2, hq.2]
      ring
    conv_lhs => rw [hsum]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
    simp only [sub_self, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hstep3 :
      (2 - p 0 - q 0) * (lambdaWel S r - lam) ≤
        (1 / 2 : ℝ) * ∑ k : Fin d, (p k.succ + q k.succ) *
          (pureWelfare S lam r 0 0 - pureWelfare S lam r k.succ k.succ) := by
    have hlb :
        ∑ k : Fin d, (p k.succ + q k.succ) * (2 * (lambdaWel S r - lam)) ≤
          ∑ k : Fin d, (p k.succ + q k.succ) *
            (pureWelfare S lam r 0 0 - pureWelfare S lam r k.succ k.succ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [pureWelfare_diag_sub]
      exact mul_le_mul_of_nonneg_left
        (by linarith [lambdaWel_le S r k])
        (add_nonneg (hp.1 k.succ) (hq.1 k.succ))
    have hlhs :
        (1 / 2 : ℝ) * ∑ k : Fin d, (p k.succ + q k.succ) * (2 * (lambdaWel S r - lam)) =
          (2 - p 0 - q 0) * (lambdaWel S r - lam) := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, simplex_sum_succ hp, simplex_sum_succ hq]
      ring
    linarith
  linarith

/-- Strict welfare dominance over all other mixed profiles (without requiring `r ∈ Δ_C`). -/
theorem lemma_3_3_strict_welfare_iff {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ)
    (r : Fin d → ℝ) :
    (∀ p q, IsSimplex p → IsSimplex q → (p ≠ e0 ∨ q ≠ e0) →
      mixedWelfare S lam r p q < mixedWelfare S lam r e0 e0) ↔
      lam < lambdaWel S r := by
  constructor
  · intro h
    rw [lt_lambdaWel_iff]
    intro k
    have hne : basisVec k.succ ≠ (e0 (d := d)) := by
      intro heq
      have h0 := congrFun heq 0
      simp [e0, basisVec] at h0
      exact Fin.succ_ne_zero k h0.symm
    have hlt := h (basisVec k.succ) (basisVec k.succ)
      (isSimplex_basisVec k.succ) (isSimplex_basisVec k.succ) (Or.inl hne)
    rw [mixedWelfare_basis, show mixedWelfare S lam r e0 e0 = pureWelfare S lam r 0 0 from
      mixedWelfare_basis S lam r 0 0] at hlt
    have hdiff := pureWelfare_diag_sub S lam r k
    linarith
  · intro hlt p q hp hq hne
    have hpos : 0 < 2 - p 0 - q 0 := by
      rcases hne with hpne | hqne
      · linarith [simplex_p0_lt_one_of_ne_e0 hp hpne, simplex_le_one hq 0]
      · linarith [simplex_le_one hp 0, simplex_p0_lt_one_of_ne_e0 hq hqne]
    have hgap := lemma_3_3_welfare_gap S lam r hp hq
    have hprod : 0 < (2 - p 0 - q 0) * (lambdaWel S r - lam) :=
      mul_pos hpos (by linarith)
    linarith

/-- **Lemma 3.3 (Part 2 — Positive truthful welfare):**
For any symmetric PSD `S` and `r ∈ Δ_C`, `λ < λ_wel(r)` implies `W^λ(e_0, e_0; r) > 0`. -/
theorem lemma_3_3_truth_welfare_pos {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ)
    {r : Fin d → ℝ} (hr : IsSimplex r) (hlt : lam < lambdaWel S r) :
    0 < mixedWelfare S lam r e0 e0 := by
  have hdom := (lemma_3_3_strict_welfare_iff S lam r).2 hlt
  have hlt0 := hdom (embedCheap r) (embedCheap r)
    (isSimplex_embedCheap hr) (isSimplex_embedCheap hr) (Or.inl (embedCheap_ne_e0 r))
  rwa [mixedWelfare_self_audit S lam hr] at hlt0

/-- **Lemma 3.3 (Part 3 — Welfare-dominance iff):**
For any symmetric PSD `S` and `r ∈ Δ_C`, `r` is welfare-dominant iff `λ < λ_wel(r)`. -/
theorem lemma_3_3_welfare_dominant_iff {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ)
    {r : Fin d → ℝ} (hr : IsSimplex r) :
    IsWelfareDominant S lam r ↔ lam < lambdaWel S r := by
  constructor
  · intro h
    exact (lemma_3_3_strict_welfare_iff S lam r).1 h.2
  · intro hlt
    exact ⟨lemma_3_3_truth_welfare_pos S lam hr hlt,
      (lemma_3_3_strict_welfare_iff S lam r).2 hlt⟩

/-- **Lemma 3.3 (Part 4 — Strong truthfulness iff):**
For any symmetric PSD `S` and `r ∈ Δ_C`, `r` is strongly truthful iff `λ < λ_st(r)`. -/
theorem lemma_3_3_strongly_truthful_iff {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ)
    {r : Fin d → ℝ} (hr : IsSimplex r) :
    IsStronglyTruthful S lam r ↔ lam < lambdaST S r := by
  unfold IsStronglyTruthful lambdaST
  rw [lt_min_iff, lemma_3_3_truthful_iff, lemma_3_3_welfare_dominant_iff S lam hr]

/-! ## 6. Corollary 3.5 (No-Audit Baseline) -/

/-- **Corollary 3.5 (Part 1 — No-audit truthfulness):**
Without audit (`r = 0`), the game is truthful iff `λ < λ_ic^base`. -/
theorem corollary_3_5_no_audit_truthful_iff {d : ℕ} [NeZero d] (S : ScoreMatrix d) (lam : ℝ) :
    IsTruthful S lam 0 ↔ lam < lambdaICBase S :=
  lemma_3_3_truthful_iff S lam 0

/-- **Corollary 3.5 (Part 2 — No-audit welfare dominance):**
Without audit (`r = 0`), the game is welfare-dominant iff `λ < λ_wel^base`. -/
theorem corollary_3_5_no_audit_welfare_dominant_iff {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (lam : ℝ) :
    IsWelfareDominant S lam 0 ↔ lam < lambdaWelBase S := by
  constructor
  · intro h
    exact (lemma_3_3_strict_welfare_iff S lam 0).1 h.2
  · intro hlt
    refine ⟨?_, (lemma_3_3_strict_welfare_iff S lam 0).2 hlt⟩
    rw [mixedWelfare_truth, auditScore_zero]
    have h0 : lam < welMargin S 0 ⟨0, NeZero.pos d⟩ :=
      lt_of_lt_of_le hlt (lambdaWel_le S 0 ⟨0, NeZero.pos d⟩)
    rw [welMargin_zero] at h0
    have hdiag : 0 ≤ S.val (⟨0, NeZero.pos d⟩ : Fin d).succ (⟨0, NeZero.pos d⟩ : Fin d).succ :=
      diag_nonneg S _
    linarith

/-- **Corollary 3.5 (Part 3 — No-audit strong truthfulness):**
Without audit (`r = 0`), the game is strongly truthful iff `λ < λ_st^base`. -/
theorem corollary_3_5_no_audit_strongly_truthful_iff {d : ℕ} [NeZero d]
    (S : ScoreMatrix d) (lam : ℝ) :
    IsStronglyTruthful S lam 0 ↔ lam < lambdaSTBase S := by
  unfold IsStronglyTruthful lambdaSTBase lambdaST
  rw [lt_min_iff, corollary_3_5_no_audit_truthful_iff,
    corollary_3_5_no_audit_welfare_dominant_iff]
  rfl

end Speakeasy
