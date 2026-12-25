/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.PartialFractions
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# The linear part: Lemma 2 and Proposition 1

This file proves that the matrix `(a_{k,n})` of the paper defines a bounded operator `A` of `ℓ²`
with `‖A x‖² + 2 (∑ x_n / (n + 1/2))² = π² ‖x‖²` (hence Lemma 2, `2√2 ‖x‖ ≤ ‖A x‖ ≤ π ‖x‖`), and
Proposition 1: the matrix `(b_{n,k})` defines a bounded operator `B` with `A B = B A = I`.
Module document: `blueprint/M03_LinearPart.md`.

The vectors `π⁻¹ (a_{·,n}, √2 / (n + 1/2))` of `ℓ² × ℝ` are orthonormal, which gives `A` and the
identity. The identities `A B = I` and `B A = I` are checked on the entries, with the sums of the
products of two rows and of two columns of `A`, which follow from Lemma 3.
-/

public section

open Filter Topology
open scoped ENNReal

namespace HB

/-- The squares of an element of `ℓ²` add up to the square of the norm. -/
theorem hasSum_sq_l2 (y : L2Seq) : HasSum (fun n ↦ y n ^ 2) (‖y‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) y

private lemma hasSum_invHalf_three_distinct {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    HasSum (fun n ↦ invHalf a n * invHalf b n * invHalf c n) 0 := by
  have h0 : (b : ℝ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  have := ((hasSum_invHalf_mul_invHalf a c).sub (hasSum_invHalf_mul_invHalf b c)).mul_left
    ((b : ℝ) - a)⁻¹
  rw [ite_eq_right hac, ite_eq_right hbc, sub_zero, mul_zero] at this
  refine this.congr_fun fun n ↦ ?_
  rw [← sub_mul, invHalf_sub_invHalf]
  field_simp

private lemma hasSum_invHalf_three_double {a b : ℤ} (hab : a ≠ b) :
    HasSum (fun n ↦ invHalf a n * invHalf b n * invHalf b n) (Real.pi ^ 2 / ((a : ℝ) - b)) := by
  refine (hasSum_halfSum_three hab).congr_fun fun n ↦ ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val, invHalf]

/-- Half of an even sum over `ℤ`. -/
private lemma hasSum_half_even {f : ℤ → ℝ} {S : ℝ} (h : HasSum f S) (hf : ∀ n, f (-n) = f n) :
    HasSum (fun k : ℕ ↦ f (k + 1)) ((S - f 0) / 2) := by
  have h2 := h.nat_add_neg
  simp only [hf, ← two_mul] at h2
  have h3 := h2.div_const 2
  simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h3
  have h4 := (hasSum_nat_add_iff' 1).2 h3
  simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_add_one] at h4
  convert h4 using 1
  ring

/-- Half of a sum over `ℤ` that is symmetric with respect to `-1/2`. -/
private lemma hasSum_half_odd {f : ℤ → ℝ} {S : ℝ} (h : HasSum f S)
    (hf : ∀ n, f (-(n + 1)) = f n) : HasSum (fun k : ℕ ↦ f k) (S / 2) := by
  have h2 := h.nat_add_neg_add_one
  simp only [hf, ← two_mul] at h2
  have h3 := h2.div_const 2
  simpa only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using h3

private lemma coeff_eq_add (k n : ℤ) : coeff k n = invHalf k n + invHalf (-k) n := by
  simp only [coeff, invHalf, Int.cast_neg, ← sub_eq_add_neg]

private lemma coeff_eq_sub (k n : ℤ) : coeff k n = invHalf n k - invHalf (-1 - n) k := by
  rw [coeff_eq_add, invHalf_comm k, invHalf_comm (-k), invHalf_neg, ← sub_eq_add_neg]

private lemma coeff_eq_mul (k n : ℤ) :
    coeff k n = (2 * (n : ℝ) + 1) * (invHalf k n * invHalf (-k) n) := by
  have h1 := add_add_half_ne_zero k n
  have h2 := add_add_half_ne_zero (-k) n
  rw [coeff_eq_add, invHalf, invHalf, div_add_div _ _ h1 h2, div_mul_div_comm, mul_one (1 : ℝ),
    mul_one_div]
  congr 1
  push_cast
  ring

private lemma coeff_neg_left (k n : ℤ) : coeff (-k) n = coeff k n := by
  rw [coeff_eq_add, coeff_eq_add, neg_neg, add_comm]

/-- The reflection `u_a(-1-n) = -u_{-a}(n)`. -/
private lemma invHalf_neg_succ (a n : ℤ) : invHalf a (-(n + 1)) = -invHalf (-a) n := by
  rw [invHalf_neg, invHalf_add, show -1 - a + 1 = -a by ring]

private lemma coeff_neg_right (k n : ℤ) : coeff k (-(n + 1)) = -coeff k n := by
  rw [coeff_eq_add, coeff_eq_add, invHalf_neg_succ, invHalf_neg_succ, neg_neg, neg_add, add_comm]

private lemma coeff_zero_left (n : ℕ) : coeff 0 ((n : ℤ) + 1) = 2 / node n := by
  simp only [coeff, node, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_zero,
    add_zero, sub_zero]
  ring

/-- The sum over all integers `k` of the product of two columns. -/
private lemma hasSum_coeff_mul_coeff {n m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) :
    HasSum (fun k ↦ coeff k n * coeff k m) (if n = m then 2 * Real.pi ^ 2 else 0) := by
  have h := (((hasSum_invHalf_mul_invHalf n m).sub (hasSum_invHalf_mul_invHalf n (-1 - m))).sub
    (hasSum_invHalf_mul_invHalf (-1 - n) m)).add (hasSum_invHalf_mul_invHalf (-1 - n) (-1 - m))
  have e1 : n ≠ -1 - m := by omega
  have e2 : -1 - n ≠ m := by omega
  have e3 : -1 - n = -1 - m ↔ n = m := by omega
  simp only [ite_eq_right e1, ite_eq_right e2, e3, sub_zero] at h
  have hv : (if n = m then 2 * Real.pi ^ 2 else 0) =
      (if n = m then Real.pi ^ 2 else 0) + (if n = m then Real.pi ^ 2 else 0) := by
    split_ifs <;> ring
  rw [hv]
  refine h.congr_fun fun k ↦ ?_
  rw [coeff_eq_sub, coeff_eq_sub]
  ring

/-- The columns of `A`: `2 / ((n + 1/2)(m + 1/2)) + ∑_{k ≥ 1} a_{k,n} a_{k,m} = π² δ_{n,m}`. -/
theorem hasSum_matA_mul_matA (n m : ℕ) :
    HasSum (fun k ↦ matA k n * matA k m)
      ((if n = m then Real.pi ^ 2 else 0) - 2 / (node n * node m)) := by
  have h := hasSum_half_even (hasSum_coeff_mul_coeff (n := (n : ℤ) + 1) (m := (m : ℤ) + 1)
    (by positivity) (by positivity)) fun k ↦ by rw [coeff_neg_left, coeff_neg_left]
  have e : (n : ℤ) + 1 = (m : ℤ) + 1 ↔ n = m := by omega
  have hv : ((if (n : ℤ) + 1 = (m : ℤ) + 1 then 2 * Real.pi ^ 2 else 0) -
      coeff 0 ((n : ℤ) + 1) * coeff 0 ((m : ℤ) + 1)) / 2 =
      (if n = m then Real.pi ^ 2 else 0) - 2 / (node n * node m) := by
    rw [coeff_zero_left, coeff_zero_left]
    simp only [e]
    split_ifs <;> ring
  rw [hv] at h
  exact h

/-- The matrix `(a_{k,n})` defines a bounded operator of `ℓ²`, with the identity
`‖A x‖² + 2 (∑ x_n / (n + 1/2))² = π² ‖x‖²`. -/
theorem exists_hasMatrix_matA : ∃ A : L2Seq →L[ℝ] L2Seq, HasMatrix A matA ∧ ∀ x : L2Seq,
    Summable (fun n ↦ x n / node n) ∧
      ‖A x‖ ^ 2 + 2 * (∑' n, x n / node n) ^ 2 = Real.pi ^ 2 * ‖x‖ ^ 2 := by
  have hcol (n : ℕ) : Memℓp (fun k ↦ matA k n) 2 :=
    TauCeti.memℓp_two_iff_summable_sq.2 <|
      (hasSum_matA_mul_matA n n).summable.congr fun k ↦ (sq _).symm
  let col (n : ℕ) : L2Seq := ⟨fun k ↦ matA k n, hcol n⟩
  let v (n : ℕ) : WithLp 2 (L2Seq × ℝ) :=
    WithLp.toLp 2 (Real.pi⁻¹ • col n, Real.pi⁻¹ * √2 / node n)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro n m
    have hc : inner ℝ (col n) (col m) =
        (if n = m then Real.pi ^ 2 else 0) - 2 / (node n * node m) :=
      (lp.hasSum_inner (col n) (col m)).unique
        ((hasSum_matA_mul_matA n m).congr_fun fun k ↦ mul_comm _ _)
    simp only [v, WithLp.prod_inner_apply, real_inner_smul_left, real_inner_smul_right,
      Real.inner_apply, hc]
    split_ifs <;> field_simp <;> rw [Real.sq_sqrt zero_le_two] <;> ring
  let V := hv.orthogonalFamily.linearIsometry
  have hV (x : L2Seq) : HasSum (fun n ↦ x n • v n) (V x) := by
    simpa using hv.orthogonalFamily.hasSum_linearIsometry x
  refine ⟨Real.pi • (WithLp.fstL 2 ℝ L2Seq ℝ ∘L V.toContinuousLinearMap), fun x k ↦ ?_,
    fun x ↦ ?_⟩
  · have h := ((hV x).mapL (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k ∘L
      WithLp.fstL 2 ℝ L2Seq ℝ)).mul_left Real.pi
    refine h.congr_fun fun n ↦ ?_
    change matA k n * x n = Real.pi * (x n * (Real.pi⁻¹ * matA k n))
    field_simp
  · have h := ((hV x).mapL (WithLp.sndL 2 ℝ L2Seq ℝ)).mul_left (Real.pi / √2)
    have h0 : √2 ≠ 0 := by positivity
    have h' : HasSum (fun n ↦ x n / node n) (Real.pi / √2 * (V x).snd) := by
      refine h.congr_fun fun n ↦ ?_
      change x n / node n = Real.pi / √2 * (x n * (Real.pi⁻¹ * √2 / node n))
      field_simp
    refine ⟨h'.summable, ?_⟩
    have hn : ‖V x‖ ^ 2 = ‖(V x).fst‖ ^ 2 + ‖(V x).snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (V x)
    rw [V.norm_map, Real.norm_eq_abs (V x).snd, sq_abs] at hn
    have hA : ‖(Real.pi • (WithLp.fstL 2 ℝ L2Seq ℝ ∘L V.toContinuousLinearMap)) x‖ =
        Real.pi * ‖(V x).fst‖ := by
      change ‖Real.pi • (V x).fst‖ = _
      rw [norm_smul, Real.norm_of_nonneg Real.pi_pos.le]
    rw [hA, h'.tsum_eq, hn, mul_pow, mul_pow, div_pow, Real.sq_sqrt zero_le_two]
    ring

/-- An operator is determined by its matrix. -/
theorem HasMatrix.unique {S T : L2Seq →L[ℝ] L2Seq} {M : ℕ → ℕ → ℝ} (hS : HasMatrix S M)
    (hT : HasMatrix T M) : S = T := by
  refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun k ↦ ?_)
  exact (hS x k).unique (hT x k)

/-- **Lemma 2.** The operator `A` maps `ℓ²` to `ℓ²` and `2√2 ‖x‖ ≤ ‖A x‖ ≤ π ‖x‖`. -/
theorem lemma2 : ∃ A : L2Seq →L[ℝ] L2Seq, HasMatrix A matA ∧
    ∀ x, 2 * √2 * ‖x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ Real.pi * ‖x‖ := by
  obtain ⟨A, hA, h⟩ := exists_hasMatrix_matA
  refine ⟨A, hA, fun x ↦ ?_⟩
  have hnode : Memℓp (fun n ↦ 1 / node n) 2 :=
    TauCeti.memℓp_two_iff_summable_sq.2 <| hasSum_inv_node_sq.summable.congr fun n ↦ by
      rw [div_pow, one_pow]
  let y : L2Seq := ⟨fun n ↦ 1 / node n, hnode⟩
  have hy : ‖y‖ ^ 2 = Real.pi ^ 2 / 2 - 4 := by
    refine (hasSum_sq_l2 y).unique (hasSum_inv_node_sq.congr_fun fun n ↦ ?_)
    change (1 / node n) ^ 2 = 1 / node n ^ 2
    rw [div_pow, one_pow]
  have hxy : inner ℝ y x = ∑' n, x n / node n := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change x n * (1 / node n) = x n / node n
    rw [mul_one_div]
  have hcs : (∑' n, x n / node n) ^ 2 ≤ (Real.pi ^ 2 / 2 - 4) * ‖x‖ ^ 2 := by
    rw [← hxy, ← hy, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y x) 2
  have h1 := (h x).2
  constructor
  · refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow]
    nlinarith [sq_nonneg (∑' n, x n / node n)]

/-- The remark after Lemma 2: `π⁻¹ A` is an isometry on the orthogonal complement of the sequence
`(1 / (n + 1/2))`. -/
theorem norm_eq_of_tsum_eq_zero {A : L2Seq →L[ℝ] L2Seq} (hA : HasMatrix A matA) {x : L2Seq}
    (hx : ∑' n, x n / node n = 0) : ‖A x‖ = Real.pi * ‖x‖ := by
  obtain ⟨A', hA', h⟩ := exists_hasMatrix_matA
  have h1 := (h x).2
  rw [hA'.unique hA, hx, zero_pow two_ne_zero, mul_zero, add_zero, ← mul_pow] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

/-- The rows of `A`: `∑_{n ≥ 1} a_{k,n} a_{j,n} (1 - (2n+1)⁻²) = π² (1 - (2k)⁻²) δ_{k,j}`. -/
theorem hasSum_matA_row (k j : ℕ) :
    HasSum (fun n ↦ matA k n * matA j n * (1 - 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2))
      (if k = j then Real.pi ^ 2 * (1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2) else 0) := by
  have hK : (0 : ℤ) < (k : ℤ) + 1 := by positivity
  have hJ : (0 : ℤ) < (j : ℤ) + 1 := by positivity
  have e : (k : ℤ) + 1 = (j : ℤ) + 1 ↔ k = j := by omega
  have h1 : HasSum (fun n : ℤ ↦ coeff ((k : ℤ) + 1) n * coeff ((j : ℤ) + 1) n)
      (if k = j then 2 * Real.pi ^ 2 else 0) := by
    have h := (((hasSum_invHalf_mul_invHalf ((k : ℤ) + 1) ((j : ℤ) + 1)).add
      (hasSum_invHalf_mul_invHalf ((k : ℤ) + 1) (-((j : ℤ) + 1)))).add
      (hasSum_invHalf_mul_invHalf (-((k : ℤ) + 1)) ((j : ℤ) + 1))).add
      (hasSum_invHalf_mul_invHalf (-((k : ℤ) + 1)) (-((j : ℤ) + 1)))
    have e1 : (k : ℤ) + 1 ≠ -((j : ℤ) + 1) := by omega
    have e2 : -((k : ℤ) + 1) ≠ (j : ℤ) + 1 := by omega
    simp only [ite_eq_right e1, ite_eq_right e2, neg_inj, e, add_zero] at h
    have hv : (if k = j then 2 * Real.pi ^ 2 else 0) =
        (if k = j then Real.pi ^ 2 else 0) + (if k = j then Real.pi ^ 2 else 0) := by
      split_ifs <;> ring
    rw [hv]
    refine h.congr_fun fun n ↦ ?_
    rw [coeff_eq_add, coeff_eq_add]
    ring
  have h2 : HasSum (fun n : ℤ ↦ invHalf ((k : ℤ) + 1) n * invHalf (-((k : ℤ) + 1)) n *
      (invHalf ((j : ℤ) + 1) n * invHalf (-((j : ℤ) + 1)) n))
      (if k = j then 2 * Real.pi ^ 2 / (2 * ((k : ℝ) + 1)) ^ 2 else 0) := by
    split_ifs with hkj
    · subst hkj
      have hne : (k : ℤ) + 1 ≠ -((k : ℤ) + 1) := by omega
      have h := hasSum_halfSum_four hne
      have hv : (((k : ℤ) + 1 : ℤ) : ℝ) - ((-((k : ℤ) + 1) : ℤ) : ℝ) = 2 * ((k : ℝ) + 1) := by
        push_cast
        ring
      rw [hv] at h
      refine h.congr_fun fun n ↦ ?_
      simp only [invHalf, Fin.prod_univ_four, Matrix.cons_val]
      ring
    · have hi : Function.Injective
          ![(k : ℤ) + 1, -((k : ℤ) + 1), (j : ℤ) + 1, -((j : ℤ) + 1)] := by
        intro a b hab
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, zero_ne_one, one_ne_zero,
            Nat.succ_eq_add_one, Nat.reduceAdd] at hab ⊢ <;> omega
      refine (hasSum_halfSum_of_injective (by omega) hi).congr_fun fun n ↦ ?_
      simp only [invHalf, Fin.prod_univ_four, Matrix.cons_val]
      ring
  have h3 := hasSum_half_odd (h1.sub h2) fun n ↦ by
    simp only [coeff_neg_right, invHalf_neg_succ, neg_neg]
    ring
  have h4 := (hasSum_nat_add_iff' 1).2 h3
  have h0 : coeff ((k : ℤ) + 1) 0 * coeff ((j : ℤ) + 1) 0 -
      invHalf ((k : ℤ) + 1) 0 * invHalf (-((k : ℤ) + 1)) 0 *
        (invHalf ((j : ℤ) + 1) 0 * invHalf (-((j : ℤ) + 1)) 0) = 0 := by
    rw [coeff_eq_mul, coeff_eq_mul, Int.cast_zero]
    ring
  simp only [Finset.sum_range_one, Nat.cast_zero, h0, sub_zero] at h4
  have hv : ((if k = j then 2 * Real.pi ^ 2 else 0) -
      (if k = j then 2 * Real.pi ^ 2 / (2 * ((k : ℝ) + 1)) ^ 2 else 0)) / 2 =
      if k = j then Real.pi ^ 2 * (1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2) else 0 := by
    split_ifs <;> ring
  rw [hv] at h4
  refine h4.congr_fun fun n ↦ ?_
  have hd : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
  simp only [matA, Nat.cast_add_one]
  rw [coeff_eq_mul ((k : ℤ) + 1), coeff_eq_mul ((j : ℤ) + 1)]
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
  field_simp

/-- The sum over `ℤ` of the product of two different columns, with the weight `u_c`, `c ∈ {-1, 0}`,
vanishes. -/
private lemma hasSum_coeff_mul_coeff_mul_invHalf_of_ne {M N c : ℤ} (hM : 0 < M) (hN : 0 < N)
    (hc : c = -1 ∨ c = 0) (h : M ≠ N) :
    HasSum (fun k ↦ coeff k M * coeff k N * invHalf c k) 0 := by
  have h' := (((hasSum_invHalf_three_distinct (a := c) (b := M) (c := N)
      (by omega) (by omega) (by omega)).sub
    (hasSum_invHalf_three_distinct (a := c) (b := M) (c := -1 - N)
      (by omega) (by omega) (by omega))).sub
    (hasSum_invHalf_three_distinct (a := c) (b := -1 - M) (c := N)
      (by omega) (by omega) (by omega))).add
    (hasSum_invHalf_three_distinct (a := c) (b := -1 - M) (c := -1 - N)
      (by omega) (by omega) (by omega))
  simp only [sub_zero, add_zero] at h'
  refine h'.congr_fun fun k ↦ ?_
  rw [coeff_eq_sub, coeff_eq_sub]
  ring

/-- The sum over `ℤ` of the square of a column, with the weight `u_c`, `c ∈ {-1, 0}`. -/
private lemma hasSum_coeff_mul_coeff_mul_invHalf_self {N c : ℤ} (hN : 0 < N)
    (hc : c = -1 ∨ c = 0) :
    HasSum (fun k ↦ coeff k N * coeff k N * invHalf c k)
      (Real.pi ^ 2 / ((c : ℝ) - N) + Real.pi ^ 2 / ((c : ℝ) - (-1 - N : ℤ))) := by
  have h' := ((hasSum_invHalf_three_double (a := c) (b := N) (by omega)).sub
    ((hasSum_invHalf_three_distinct (a := c) (b := N) (c := -1 - N)
      (by omega) (by omega) (by omega)).mul_left 2)).add
    (hasSum_invHalf_three_double (a := c) (b := -1 - N) (by omega))
  rw [mul_zero, sub_zero] at h'
  refine h'.congr_fun fun k ↦ ?_
  rw [coeff_eq_sub]
  ring

/-- The sum over `ℤ` of the product of two columns with the weight
`1 + (u_{-1} - u_0) / 4`. -/
private lemma hasSum_coeff_mul_coeff_weighted (m n : ℕ) :
    HasSum (fun k ↦ coeff k (m + 1) * coeff k (n + 1) * (1 + (invHalf (-1) k - invHalf 0 k) / 4))
      (if m = n then 2 * (Real.pi ^ 2 / (1 - 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2)) else 0) := by
  have hM : (0 : ℤ) < (m : ℤ) + 1 := by positivity
  have hN : (0 : ℤ) < (n : ℤ) + 1 := by positivity
  have hMN : (m : ℤ) + 1 = (n : ℤ) + 1 ↔ m = n := by omega
  have h1 := hasSum_coeff_mul_coeff hM.le hN.le
  simp only [hMN] at h1
  have key (a b : ℝ)
      (ha : HasSum (fun k ↦ coeff k (m + 1) * coeff k (n + 1) * invHalf (-1) k) a)
      (hb : HasSum (fun k ↦ coeff k (m + 1) * coeff k (n + 1) * invHalf 0 k) b) :
      HasSum (fun k ↦ coeff k (m + 1) * coeff k (n + 1) * (1 + (invHalf (-1) k - invHalf 0 k) / 4))
        ((if m = n then 2 * Real.pi ^ 2 else 0) + (a - b) / 4) :=
    (h1.add ((ha.sub hb).div_const 4)).congr_fun fun k ↦ by ring
  split_ifs with h
  · subst h
    have h2 := key _ _ (hasSum_coeff_mul_coeff_mul_invHalf_self hN (Or.inl rfl))
      (hasSum_coeff_mul_coeff_mul_invHalf_self hN (Or.inr rfl))
    rw [ite_eq_left rfl] at h2
    convert h2 using 1
    have e1 : ((-1 : ℤ) : ℝ) - ((m : ℤ) + 1 : ℤ) = -((m : ℝ) + 1 + 1) := by push_cast; ring
    have e2 : ((-1 : ℤ) : ℝ) - (-1 - ((m : ℤ) + 1) : ℤ) = (m : ℝ) + 1 := by push_cast; ring
    have e3 : ((0 : ℤ) : ℝ) - ((m : ℤ) + 1 : ℤ) = -((m : ℝ) + 1) := by push_cast; ring
    have e4 : ((0 : ℤ) : ℝ) - (-1 - ((m : ℤ) + 1) : ℤ) = (m : ℝ) + 1 + 1 := by push_cast; ring
    rw [e1, e2, e3, e4]
    have hx : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    generalize (m : ℝ) + 1 = x at hx ⊢
    have e5 : 1 - 1 / (2 * x + 1) ^ 2 = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
      have : 2 * x + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [e5]
    simp only [div_neg]
    field_simp
    ring
  · have hne : (m : ℤ) + 1 ≠ (n : ℤ) + 1 := by omega
    have h2 := key _ _
      (hasSum_coeff_mul_coeff_mul_invHalf_of_ne hM hN (Or.inl rfl) hne)
      (hasSum_coeff_mul_coeff_mul_invHalf_of_ne hM hN (Or.inr rfl) hne)
    rwa [ite_eq_right h, sub_zero, zero_div, add_zero] at h2

/-- The weight `(1 - (2k)⁻²)⁻¹` as a combination of `u_{-1}(k)` and `u_0(k)`, `k ≥ 1`. -/
private lemma inv_one_sub_one_div_sq (k : ℕ) :
    (1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2)⁻¹ = 1 + (invHalf (-1) (k + 1) - invHalf 0 (k + 1)) / 4 := by
  have h := invHalf_sub_invHalf (-1) 0 (k + 1)
  rw [Int.cast_zero, zero_sub, Int.cast_neg, Int.cast_one, neg_neg, one_mul] at h
  have e1 : invHalf (-1) (k + 1) = 1 / (((k : ℝ) + 1) - 1 / 2) := by
    simp only [invHalf]
    push_cast
    ring
  have e2 : invHalf 0 (k + 1) = 1 / (((k : ℝ) + 1) + 1 / 2) := by
    simp only [invHalf]
    push_cast
    ring
  rw [h, e1, e2]
  have hx : (1 : ℝ) ≤ (k : ℝ) + 1 := by simp
  generalize (k : ℝ) + 1 = x at hx ⊢
  have h3 : (2 * x) ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
  have h4 : (2 * x) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have e3 : (x - 1 / 2) * (x + 1 / 2) = ((2 * x) ^ 2 - 1) / 4 := by ring
  rw [one_sub_div h4, inv_div, div_mul_div_comm, mul_one, e3, one_div_div, div_eq_iff h3,
    add_mul, one_mul, div_right_comm, div_self four_ne_zero,
    one_div_mul_cancel h3]
  ring

/-- The columns of `A` with weights: `∑_{k ≥ 1} a_{k,m} a_{k,n} / (1 - (2k)⁻²)` is
`π² / (1 - (2n+1)⁻²) δ_{m,n}`. -/
theorem hasSum_matA_column (m n : ℕ) :
    HasSum (fun k ↦ matA k m * matA k n / (1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2))
      (if m = n then Real.pi ^ 2 / (1 - 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2) else 0) := by
  have h3 := hasSum_half_even (hasSum_coeff_mul_coeff_weighted m n) fun k ↦ by
    have h0 : invHalf 0 (-k) = -invHalf (-1) k := by rw [invHalf_neg, sub_zero]
    have h1 : invHalf (-1) (-k) = -invHalf 0 k := by
      rw [invHalf_neg, sub_neg_eq_add, neg_add_cancel]
    rw [coeff_neg_left, coeff_neg_left, h0, h1, neg_sub_neg]
  have h0 : 1 + (invHalf (-1) 0 - invHalf 0 0) / 4 = 0 := by
    norm_num [invHalf]
  have hv : ((if m = n then 2 * (Real.pi ^ 2 / (1 - 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2)) else 0) -
      coeff 0 (m + 1) * coeff 0 (n + 1) * (1 + (invHalf (-1) 0 - invHalf 0 0) / 4)) / 2 =
      if m = n then Real.pi ^ 2 / (1 - 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2) else 0 := by
    rw [h0, mul_zero, sub_zero]
    split_ifs <;> ring
  rw [hv] at h3
  refine h3.congr_fun fun k ↦ ?_
  rw [div_eq_mul_inv, inv_one_sub_one_div_sq]
  rfl

/-- The entries of an operator with a matrix, on the vectors of the canonical basis. -/
private lemma HasMatrix.apply_single {T : L2Seq →L[ℝ] L2Seq} {M : ℕ → ℕ → ℝ} (hT : HasMatrix T M)
    (j k : ℕ) : T (lp.single 2 j 1) k = M k j := by
  have h : HasSum (fun n ↦ M k n * (lp.single 2 j (1 : ℝ) : L2Seq) n) (M k j) := by
    have h' := hasSum_single (f := fun n ↦ M k n * (lp.single 2 j (1 : ℝ) : L2Seq) n) j
      fun n hn ↦ by rw [lp.single_apply_ne _ _ _ hn, mul_zero]
    rwa [lp.single_apply_self, mul_one] at h'
  exact (hT _ k).unique h

/-- The adjoint of an operator with a matrix has the transposed matrix. -/
private lemma HasMatrix.adjoint {T : L2Seq →L[ℝ] L2Seq} {M : ℕ → ℕ → ℝ} (hT : HasMatrix T M) :
    HasMatrix (ContinuousLinearMap.adjoint T) fun n k ↦ M k n := by
  intro y n
  have h : ContinuousLinearMap.adjoint T y n = inner ℝ (T (lp.single 2 n 1)) y := by
    rw [← ContinuousLinearMap.adjoint_inner_right, lp.inner_single_left, Real.inner_apply,
      one_mul]
  rw [h]
  refine (lp.hasSum_inner (T (lp.single 2 n 1)) y).congr_fun fun k ↦ ?_
  rw [Real.inner_apply, hT.apply_single]

/-- Operators that have the same entries on the canonical basis are equal. -/
private lemma ext_apply_single {S T : L2Seq →L[ℝ] L2Seq}
    (h : ∀ j k, S (lp.single 2 j 1) k = T (lp.single 2 j 1) k) : S = T := by
  refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun j ↦ ContinuousLinearMap.ext_ring ?_
  exact lp.ext (funext (h j))

/-- The weights `1 - (2n+1)⁻²` of the rows of `B` are in `(0, 1]`. -/
private lemma rowWeight_mem_Ioc (n : ℕ) :
    1 - 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [h0]
  have h2 : 0 ≤ 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- The numbers `1 - (2k)⁻²` are at least `1/2`. -/
private lemma half_le_colWeight (k : ℕ) : 1 / 2 ≤ 1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2 := by
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 1 / (2 * ((k : ℝ) + 1)) ^ 2 ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by nlinarith [h0])
  linarith

/-- The matrix `(b_{n,k})` defines a bounded operator `B = π⁻² D₁ A† D₂` of `ℓ²`, where `D₁` and
`D₂` are diagonal. -/
private lemma exists_hasMatrix_matB : ∃ B : L2Seq →L[ℝ] L2Seq, HasMatrix B matB := by
  obtain ⟨A, hA, -⟩ := exists_hasMatrix_matA
  have hd₁ : Memℓp (fun n : ℕ ↦ 1 - 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2) ∞ := by
    refine memℓp_infty ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (rowWeight_mem_Ioc n).1.le]
    exact (rowWeight_mem_Ioc n).2
  have hd₂ : Memℓp (fun k : ℕ ↦ (1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2)⁻¹) ∞ := by
    refine memℓp_infty ⟨2, Set.forall_mem_range.2 fun k ↦ ?_⟩
    have h := half_le_colWeight k
    rw [Real.norm_of_nonneg (inv_nonneg.2 (le_trans (by norm_num) h))]
    exact inv_le_of_inv_le₀ two_pos (by rwa [← one_div])
  refine ⟨(Real.pi ^ 2)⁻¹ • (lp.diagonalCLM ⟨_, hd₁⟩ ∘L ContinuousLinearMap.adjoint A ∘L
    lp.diagonalCLM ⟨_, hd₂⟩), fun x n ↦ ?_⟩
  have h := (hA.adjoint (lp.diagonalCLM ⟨_, hd₂⟩ x) n).mul_left
    ((Real.pi ^ 2)⁻¹ * (1 - 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2))
  simp only [lp.diagonalCLM_apply] at h
  simp only [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, lp.diagonalCLM_apply]
  rw [← mul_assoc]
  refine h.congr_fun fun k ↦ ?_
  simp only [matB, matA, div_eq_mul_inv, mul_inv]
  ring

/-- **Proposition 1.** The matrix `(b_{n,k})` defines a bounded operator `B` of `ℓ²`, and
`A B = B A = I`. -/
theorem proposition1 : ∃ A B : L2Seq →L[ℝ] L2Seq, HasMatrix A matA ∧ HasMatrix B matB ∧
    A ∘L B = ContinuousLinearMap.id ℝ L2Seq ∧ B ∘L A = ContinuousLinearMap.id ℝ L2Seq := by
  obtain ⟨A, hA, -⟩ := exists_hasMatrix_matA
  obtain ⟨B, hB⟩ := exists_hasMatrix_matB
  have hone (j k : ℕ) : (lp.single 2 j (1 : ℝ) : L2Seq) k = if k = j then 1 else 0 := by
    split_ifs with h
    · rw [h, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ h]
  have hπ := Real.pi_ne_zero
  refine ⟨A, B, hA, hB, ext_apply_single fun j k ↦ ?_, ext_apply_single fun j k ↦ ?_⟩
  -- `A B = I`, from the sums over the rows of `A`
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hone]
    refine (hA _ k).unique ?_
    have h := (hasSum_matA_row k j).mul_left
      ((Real.pi ^ 2)⁻¹ * (1 - 1 / (2 * ((j : ℝ) + 1)) ^ 2)⁻¹)
    have hv : (Real.pi ^ 2)⁻¹ * (1 - 1 / (2 * ((j : ℝ) + 1)) ^ 2)⁻¹ *
        (if k = j then Real.pi ^ 2 * (1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2) else 0) =
        if k = j then 1 else 0 := by
      split_ifs with hkj
      · have h0 : (1 : ℝ) - 1 / (2 * ((j : ℝ) + 1)) ^ 2 ≠ 0 :=
          (lt_of_lt_of_le (by norm_num) (half_le_colWeight j)).ne'
        rw [hkj, mul_mul_mul_comm, inv_mul_cancel₀ (pow_ne_zero 2 hπ), inv_mul_cancel₀ h0,
          one_mul]
      · rw [mul_zero]
    rw [hv] at h
    refine h.congr_fun fun n ↦ ?_
    rw [hB.apply_single]
    simp only [matB, matA, div_eq_mul_inv, mul_inv]
    ring
  -- `B A = I`, from the sums over the columns of `A`
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hone]
    refine (hB _ k).unique ?_
    have h := (hasSum_matA_column j k).mul_left
      ((Real.pi ^ 2)⁻¹ * (1 - 1 / (2 * ((k : ℝ) + 1) + 1) ^ 2))
    have hv : (Real.pi ^ 2)⁻¹ * (1 - 1 / (2 * ((k : ℝ) + 1) + 1) ^ 2) *
        (if j = k then Real.pi ^ 2 / (1 - 1 / (2 * ((k : ℝ) + 1) + 1) ^ 2) else 0) =
        if k = j then 1 else 0 := by
      by_cases hkj : k = j
      · rw [ite_eq_left hkj.symm, ite_eq_left hkj, div_eq_mul_inv (Real.pi ^ 2),
          mul_mul_mul_comm, inv_mul_cancel₀ (pow_ne_zero 2 hπ),
          mul_inv_cancel₀ (rowWeight_mem_Ioc k).1.ne', one_mul]
      · rw [ite_eq_right (Ne.symm hkj), ite_eq_right hkj, mul_zero]
    rw [hv] at h
    refine h.congr_fun fun i ↦ ?_
    rw [hA.apply_single]
    simp only [matB, matA, div_eq_mul_inv, mul_inv]
    ring

/-- The bound `‖B x‖ ≤ (2√2)⁻¹ ‖x‖`. -/
theorem HasMatrix.norm_apply_le {B : L2Seq →L[ℝ] L2Seq} (hB : HasMatrix B matB) (x : L2Seq) :
    ‖B x‖ ≤ (2 * √2)⁻¹ * ‖x‖ := by
  obtain ⟨A, B', hA, hB', hAB, -⟩ := proposition1
  obtain ⟨A', hA', h⟩ := lemma2
  rw [hB.unique hB']
  have hx : A (B' x) = x := by
    rw [← ContinuousLinearMap.comp_apply, hAB, ContinuousLinearMap.id_apply]
  have h1 := (h (B' x)).1
  rw [hA'.unique hA, hx] at h1
  rw [inv_mul_eq_div, le_div_iff₀' (by positivity)]
  exact h1

end HB
