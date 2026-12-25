/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.LinearPart
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The nonlinear part: the two estimates of `B Q` in the proof of Theorem 3

The paper writes equation (8) as `A δ + Q δ = w` (equation (9)). This file proves that the series
which defines `Q ξ` converges and that `Q ξ ∈ ℓ²` if `‖ξ‖ < 1/2` (`hasSum_nonlin`,
`memℓp_nonlin`), the equivalence of (8) and (9) (`isSolution_iff`), and the two estimates used for
Theorem 3 (pp. 86-87): the bound of `‖B Q ξ‖` (`norm_apply_nonlin_le`) and the Lipschitz bound
(`norm_apply_nonlin_sub_le`). Module document: `blueprint/M04_Nonlinear.md`.

The `n`-th term of `(Q ξ)_k` is `a_{k,n} α_n + β⁺ + β⁻`, where `α_n` is the integral of
`cos πy - 1` and `β^±` are integrals of `y cos πy / (T (T - y))`, `T = n + 1/2 ± k`. The
remainders are bounded by the positive matrix `D` with entries `(n + 1/2 ± k)⁻²`, which is bounded
on `ℓ²` by a Schur test (13).
-/

public section

open Filter Topology

namespace HB

/-- The matrix `D` of the paper: `d_{n,k} = 1 / (n + 1/2 + k)² + 1 / (n + 1/2 - k)²`. -/
@[expose] noncomputable def matD (k n : ℕ) : ℝ :=
  1 / (node n + ((k : ℝ) + 1)) ^ 2 + 1 / (node n - ((k : ℝ) + 1)) ^ 2

/-- The number `c(ε) = 1/2 + 2ε / (3 (1 - 2ε))`. -/
@[expose] noncomputable def cEps (ε : ℝ) : ℝ := 1 / 2 + 2 * ε / (3 * (1 - 2 * ε))

/-- The coordinates of `toL2 f` are `f`, if `f ∈ ℓ²`. -/
theorem coeFn_toL2 {f : ℕ → ℝ} (h : Memℓp f 2) : ⇑(toL2 f) = f := by
  rw [toL2, dite_eq_left h]

/-- A sequence dominated by a multiple of an `ℓ²` sequence is in `ℓ²`, with the norm bound. -/
private lemma exists_of_abs_le {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (g : L2Seq)
    (h : ∀ n, |f n| ≤ C * |g n|) : ∃ F : L2Seq, ⇑F = f ∧ ‖F‖ ≤ C * ‖g‖ := by
  have hle : ∀ n, ‖f n‖ ≤ ‖(C • g) n‖ := fun n ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
    exact h n
  have hf : Memℓp f 2 := TauCeti.memℓp_two_iff_summable_sq.2 <|
    Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _)
      (fun n ↦ by simpa only [sq_abs, Real.norm_eq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (hle n) 2)
      (hasSum_sq_l2 (C • g)).summable
  refine ⟨⟨f, hf⟩, rfl, (lp.norm_mono two_ne_zero (y := C • g) hle).trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hC]

/-- `|x_n| ≤ ‖x‖` in `ℓ²`. -/
private lemma abs_apply_le_norm (x : L2Seq) (n : ℕ) : |x n| ≤ ‖x‖ :=
  lp.norm_apply_le_norm two_ne_zero x n

/-- The entries of a row times a bounded sequence are summable. -/
private lemma summable_mul_of_abs_le {a f : ℕ → ℝ} {C : ℝ} (hs : Summable a)
    (hf : ∀ n, |f n| ≤ C) : Summable fun n ↦ a n * f n :=
  Summable.of_norm_bounded (hs.abs.mul_right C) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf n) (abs_nonneg _)

/-- Schur test with constant weights for a matrix with nonnegative entries. -/
private lemma exists_hasMatrix_of_schur {M : ℕ → ℕ → ℝ} {R : ℝ}
    (hM : ∀ k n, 0 ≤ M k n) (hrow : ∀ k, Summable (M k) ∧ ∑' n, M k n ≤ R)
    (hcol : ∀ n, Summable (fun k ↦ M k n) ∧ ∑' k, M k n ≤ R) :
    ∃ D : L2Seq →L[ℝ] L2Seq, HasMatrix D M ∧ ∀ x, ‖D x‖ ≤ R * ‖x‖ := by
  have hR : 0 ≤ R := (tsum_nonneg (hM 0)).trans (hrow 0).2
  have hs : ∀ (x : L2Seq) k, Summable fun n ↦ M k n * x n := fun x k ↦
    summable_mul_of_abs_le (hrow k).1 (abs_apply_le_norm x)
  have hs2 : ∀ (x : L2Seq) k, Summable fun n ↦ M k n * x n ^ 2 := fun x k ↦
    summable_mul_of_abs_le (C := ‖x‖ ^ 2) (hrow k).1 fun n ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_norm x n) 2
  have hcs : ∀ (x : L2Seq) k, (∑' n, M k n * x n) ^ 2 ≤ R * ∑' n, M k n * x n ^ 2 := by
    intro x k
    refine le_of_tendsto' ((hs x k).hasSum.pow 2) fun t ↦ ?_
    have h1 : (∑ n ∈ t, M k n * x n) ^ 2 ≤ (∑ n ∈ t, M k n) * ∑ n ∈ t, M k n * x n ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t (fun n _ ↦ hM k n)
        (fun n _ ↦ mul_nonneg (hM k n) (sq_nonneg _)) fun n _ ↦ le_of_eq (by ring)
    refine h1.trans (mul_le_mul
      (((hrow k).1.sum_le_tsum t fun n _ ↦ hM k n).trans (hrow k).2)
      ((hs2 x k).sum_le_tsum t fun n _ ↦ mul_nonneg (hM k n) (sq_nonneg _))
      (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hM k n) (sq_nonneg _)) hR)
  have key : ∀ (x : L2Seq) (s : Finset ℕ),
      ∑ k ∈ s, (∑' n, M k n * x n) ^ 2 ≤ (R * ‖x‖) ^ 2 := by
    intro x s
    have hsum : HasSum (fun n ↦ ∑ k ∈ s, M k n * x n ^ 2) (∑ k ∈ s, ∑' n, M k n * x n ^ 2) :=
      hasSum_sum fun k _ ↦ (hs2 x k).hasSum
    have hle : ∑ k ∈ s, ∑' n, M k n * x n ^ 2 ≤ R * ‖x‖ ^ 2 := by
      refine hasSum_le (fun n ↦ ?_) hsum ((hasSum_sq_l2 x).mul_left R)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (((hcol n).1.sum_le_tsum s fun k _ ↦ hM k n).trans (hcol n).2) (sq_nonneg _)
    calc ∑ k ∈ s, (∑' n, M k n * x n) ^ 2
        ≤ ∑ k ∈ s, R * ∑' n, M k n * x n ^ 2 := Finset.sum_le_sum fun k _ ↦ hcs x k
      _ ≤ R * (R * ‖x‖ ^ 2) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hle hR
      _ = (R * ‖x‖) ^ 2 := by ring
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have key' : ∀ (x : L2Seq) (s : Finset ℕ),
      ∑ k ∈ s, ‖∑' n, M k n * x n‖ ^ (2 : ENNReal).toReal ≤
        (R * ‖x‖) ^ (2 : ENNReal).toReal := fun x s ↦ by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using key x s
  let T : L2Seq →ₗ[ℝ] L2Seq :=
    { toFun := fun x ↦ ⟨fun k ↦ ∑' n, M k n * x n, memℓp_gen' (key' x)⟩
      map_add' := fun x y ↦ by
        ext k
        change ∑' n, M k n * (x n + y n) = (∑' n, M k n * x n) + ∑' n, M k n * y n
        rw [← (hs x k).tsum_add (hs y k)]
        exact tsum_congr fun n ↦ by ring
      map_smul' := fun c x ↦ by
        ext k
        change ∑' n, M k n * (c * x n) = c * ∑' n, M k n * x n
        rw [← tsum_mul_left]
        exact tsum_congr fun n ↦ by ring }
  have hT : ∀ x, ‖T x‖ ≤ R * ‖x‖ := fun x ↦
    lp.norm_le_of_forall_sum_le h2 (mul_nonneg hR (norm_nonneg x)) (key' x)
  exact ⟨T.mkContinuous R hT, fun x k ↦ (hs x k).hasSum, hT⟩

/-- The sum of `1 / (m + 1/2)²` over distinct integers is at most `π²`. -/
private lemma tsum_inj_inv_sq_le {α : Type*} {e : α → ℤ} (he : Function.Injective e) :
    Summable (fun a ↦ 1 / ((e a : ℝ) + 1 / 2) ^ 2) ∧
      ∑' a, 1 / ((e a : ℝ) + 1 / 2) ^ 2 ≤ Real.pi ^ 2 := by
  have h : HasSum (fun m : ℤ ↦ 1 / ((m : ℝ) + 1 / 2) ^ 2) (Real.pi ^ 2) :=
    (hasSum_invHalf_sq 0).congr_fun fun m ↦ by
      rw [invHalf, Int.cast_zero, add_zero, div_pow, one_pow]
  have hs := h.summable.comp_injective he
  refine ⟨hs, ?_⟩
  rw [← h.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj e he (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hs h.summable

/-- `n + 1/2 + k` is a half-integer. -/
private lemma node_add_eq (n k : ℕ) :
    node n + ((k : ℝ) + 1) = (((n : ℤ) + k + 2 : ℤ) : ℝ) + 1 / 2 := by
  simp only [node]; push_cast; ring

/-- `n + 1/2 - k` is a half-integer. -/
private lemma node_sub_eq (n k : ℕ) :
    node n - ((k : ℝ) + 1) = (((n : ℤ) - k : ℤ) : ℝ) + 1 / 2 := by
  simp only [node]; push_cast; ring

/-- A half-integer has absolute value at least `1/2`. -/
private lemma half_le_abs_int_add_half (m : ℤ) : (1 / 2 : ℝ) ≤ |(m : ℝ) + 1 / 2| := by
  rcases le_or_gt 0 m with h | h
  · have : (0 : ℝ) ≤ m := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    exact le_trans (by linarith) (neg_le_abs _)

/-- The rows of `D`. -/
private lemma matD_row (k : ℕ) : Summable (matD k) ∧ ∑' n, matD k n ≤ 1 / 2 + Real.pi ^ 2 := by
  have h0 := hasSum_inv_node_sq
  have h1 : HasSum (fun n ↦ 1 / node (n + 1) ^ 2) (Real.pi ^ 2 / 2 - 4 - 1 / node 0 ^ 2) := by
    have := (hasSum_nat_add_iff' 1).2 h0
    simpa only [Finset.sum_range_one] using this
  have hle : ∀ n, 1 / (node n + ((k : ℝ) + 1)) ^ 2 ≤ 1 / node (n + 1) ^ 2 := by
    intro n
    have hn : 0 < node (n + 1) := by unfold node; positivity
    have : node (n + 1) ≤ node n + ((k : ℝ) + 1) := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      simp only [node]; push_cast; linarith
    exact one_div_le_one_div_of_le (pow_pos hn 2) (pow_le_pow_left₀ hn.le this 2)
  have hsp : Summable fun n ↦ 1 / (node n + ((k : ℝ) + 1)) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle h1.summable
  have htp : ∑' n, 1 / (node n + ((k : ℝ) + 1)) ^ 2 ≤ 1 / 2 := by
    refine (hsp.tsum_le_tsum hle h1.summable).trans ?_
    rw [h1.tsum_eq, show node 0 = 3 / 2 by norm_num [node]]
    nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hm := tsum_inj_inv_sq_le (e := fun n : ℕ ↦ (n : ℤ) - k) fun a b h ↦ by
    simpa using h
  simp only [← node_sub_eq] at hm
  refine ⟨hsp.add hm.1, ?_⟩
  unfold matD
  rw [hsp.tsum_add hm.1]
  exact add_le_add htp hm.2

/-- The columns of `D`. -/
private lemma matD_col (n : ℕ) :
    Summable (fun k ↦ matD k n) ∧ ∑' k, matD k n ≤ Real.pi ^ 2 := by
  obtain ⟨e, hl, hr⟩ : ∃ e : ℕ ⊕ ℕ → ℤ, (∀ k : ℕ, e (.inl k) = (n : ℤ) + k + 2) ∧
      ∀ k : ℕ, e (.inr k) = (n : ℤ) - k :=
    ⟨Sum.elim (fun k : ℕ ↦ (n : ℤ) + k + 2) fun k : ℕ ↦ (n : ℤ) - k, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he : Function.Injective e := by
    rintro (a | a) (b | b) h <;> simp only [hl, hr] at h
    · exact congrArg _ (by omega)
    · omega
    · omega
    · exact congrArg _ (by omega)
  obtain ⟨hs, ht⟩ := tsum_inj_inv_sq_le he
  have h1 : Summable fun k : ℕ ↦ 1 / (node n + ((k : ℝ) + 1)) ^ 2 :=
    (hs.comp_injective Sum.inl_injective).congr fun k ↦ by
      rw [Function.comp_apply, hl, ← node_add_eq]
  have h2 : Summable fun k : ℕ ↦ 1 / (node n - ((k : ℝ) + 1)) ^ 2 :=
    (hs.comp_injective Sum.inr_injective).congr fun k ↦ by
      rw [Function.comp_apply, hr, ← node_sub_eq]
  have h : HasSum (fun a ↦ 1 / ((e a : ℝ) + 1 / 2) ^ 2)
      ((∑' k : ℕ, 1 / (node n + ((k : ℝ) + 1)) ^ 2) +
        ∑' k : ℕ, 1 / (node n - ((k : ℝ) + 1)) ^ 2) :=
    HasSum.sum
      (h1.hasSum.congr_fun fun k ↦ by rw [Function.comp_apply, hl, ← node_add_eq])
      (h2.hasSum.congr_fun fun k ↦ by rw [Function.comp_apply, hr, ← node_sub_eq])
  rw [h.tsum_eq] at ht
  have h' : HasSum (fun k ↦ matD k n) ((∑' k : ℕ, 1 / (node n + ((k : ℝ) + 1)) ^ 2) +
      ∑' k : ℕ, 1 / (node n - ((k : ℝ) + 1)) ^ 2) := h1.hasSum.add h2.hasSum
  exact ⟨h'.summable, h'.tsum_eq.trans_le ht⟩

/-- `D` has nonnegative entries. -/
private lemma matD_nonneg (k n : ℕ) : 0 ≤ matD k n := by unfold matD; positivity

/-- (13): `D` is bounded on `ℓ²` with norm at most `1/2 + 6 ζ(2) = 1/2 + π²`. -/
theorem exists_hasMatrix_matD : ∃ D : L2Seq →L[ℝ] L2Seq, HasMatrix D matD ∧
    ∀ x, ‖D x‖ ≤ (1 / 2 + Real.pi ^ 2) * ‖x‖ :=
  exists_hasMatrix_of_schur matD_nonneg matD_row fun n ↦
    ⟨(matD_col n).1, (matD_col n).2.trans (by linarith)⟩

/-- A denominator `T - y` with `|y| < 1/2 ≤ |T|` does not vanish. -/
private lemma sub_ne_zero_of_small {T y ε : ℝ} (hT : 1 / 2 ≤ |T|) (hε : ε < 1 / 2)
    (hy : |y| ≤ ε) : T - y ≠ 0 := fun h ↦ by
  rw [sub_eq_zero] at h
  rw [h] at hT
  linarith

/-- Points between two points of `[-ε, ε]` stay there. -/
private lemma abs_le_of_mem_uIcc {u v y ε : ℝ} (hu : |u| ≤ ε) (hv : |v| ≤ ε)
    (hy : y ∈ Set.uIcc u v) : |y| ≤ ε :=
  abs_le.2 (Set.uIcc_subset_Icc (abs_le.1 hu) (abs_le.1 hv) hy)

/-- `1/2 ≤ |n + 1/2 + k|`. -/
private lemma half_le_abs_node_add (n k : ℕ) : 1 / 2 ≤ |node n + ((k : ℝ) + 1)| := by
  rw [node_add_eq]; exact half_le_abs_int_add_half _

/-- `1/2 ≤ |n + 1/2 - k|`. -/
private lemma half_le_abs_node_sub (n k : ℕ) : 1 / 2 ≤ |node n - ((k : ℝ) + 1)| := by
  rw [node_sub_eq]; exact half_le_abs_int_add_half _

/-- `a_{k,n} = 1 / (n + 1/2 + k) + 1 / (n + 1/2 - k)`. -/
private lemma matA_eq (k n : ℕ) :
    matA k n = 1 / (node n + ((k : ℝ) + 1)) + 1 / (node n - ((k : ℝ) + 1)) := by
  simp only [matA, coeff, node]; push_cast; ring

/-- The integrand of the `n`-th term of `(Q ξ)_k`. -/
private noncomputable def qTerm (k n : ℕ) (y : ℝ) : ℝ :=
  Real.cos (Real.pi * y) / (node n - y + ((k : ℝ) + 1)) - 1 / (node n + ((k : ℝ) + 1)) +
    (Real.cos (Real.pi * y) / (node n - y - ((k : ℝ) + 1)) - 1 / (node n - ((k : ℝ) + 1)))

private lemma qTerm_eq (k n : ℕ) (y : ℝ) :
    qTerm k n y =
      Real.cos (Real.pi * y) / (node n + ((k : ℝ) + 1) - y) - 1 / (node n + ((k : ℝ) + 1)) +
        (Real.cos (Real.pi * y) / (node n - ((k : ℝ) + 1) - y) -
          1 / (node n - ((k : ℝ) + 1))) := by
  rw [qTerm, show node n - y + ((k : ℝ) + 1) = node n + ((k : ℝ) + 1) - y by ring,
    show node n - y - ((k : ℝ) + 1) = node n - ((k : ℝ) + 1) - y by ring]

private lemma intervalIntegrable_cos_div {T u v ε : ℝ} (hT : 1 / 2 ≤ |T|) (hε : ε < 1 / 2)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
    IntervalIntegrable (fun y ↦ Real.cos (Real.pi * y) / (T - y)) MeasureTheory.volume u v :=
  ContinuousOn.intervalIntegrable <|
    (by fun_prop : Continuous fun y ↦ Real.cos (Real.pi * y)).continuousOn.div
      (by fun_prop : Continuous fun y : ℝ ↦ T - y).continuousOn fun _ hy ↦
        sub_ne_zero_of_small hT hε (abs_le_of_mem_uIcc hu hv hy)

private lemma intervalIntegrable_qTerm (k n : ℕ) {u v ε : ℝ} (hε : ε < 1 / 2) (hu : |u| ≤ ε)
    (hv : |v| ≤ ε) : IntervalIntegrable (qTerm k n) MeasureTheory.volume u v := by
  rw [funext (qTerm_eq k n)]
  exact ((intervalIntegrable_cos_div (half_le_abs_node_add n k) hε hu hv).sub
    intervalIntegrable_const).add
      ((intervalIntegrable_cos_div (half_le_abs_node_sub n k) hε hu hv).sub
        intervalIntegrable_const)

private lemma intervalIntegrable_rem {T u v ε : ℝ} (hT : 1 / 2 ≤ |T|) (hε : ε < 1 / 2)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
    IntervalIntegrable (fun y ↦ y * Real.cos (Real.pi * y) / (T * (T - y)))
      MeasureTheory.volume u v := by
  have hT0 : T ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hT)
  exact ContinuousOn.intervalIntegrable <|
    (by fun_prop : Continuous fun y ↦ y * Real.cos (Real.pi * y)).continuousOn.div
      (by fun_prop : Continuous fun y : ℝ ↦ T * (T - y)).continuousOn fun _ hy ↦
        mul_ne_zero hT0 (sub_ne_zero_of_small hT hε (abs_le_of_mem_uIcc hu hv hy))

/-- The pointwise bound of the remainder. -/
private lemma abs_rem_le {T y ε : ℝ} (hT : 1 / 2 ≤ |T|) (hε : ε < 1 / 2) (hy : |y| ≤ ε) :
    |y * Real.cos (Real.pi * y) / (T * (T - y))| ≤
      1 / T ^ 2 * (|y| + 2 / (1 - 2 * ε) * y ^ 2) := by
  have hT0 : T ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hT)
  have hd := sub_ne_zero_of_small hT hε hy
  have h1 : 0 < 1 - 2 * ε := by linarith
  have hfrac : |y / (T - y)| ≤ 2 / (1 - 2 * ε) * |y| := by
    have hlow : (1 - 2 * ε) / 2 ≤ |T - y| := by
      have := abs_sub_abs_le_abs_sub T y
      linarith
    rw [abs_div, div_le_iff₀ (abs_pos.2 hd)]
    calc |y| = 2 / (1 - 2 * ε) * |y| * ((1 - 2 * ε) / 2) := by field_simp
      _ ≤ 2 / (1 - 2 * ε) * |y| * |T - y| :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  have hid : y * Real.cos (Real.pi * y) / (T * (T - y)) =
      1 / T ^ 2 * (y * Real.cos (Real.pi * y) * (1 + y / (T - y))) := by
    field_simp
    ring
  rw [hid, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / T ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc : |y * Real.cos (Real.pi * y)| ≤ |y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |1 + y / (T - y)| ≤ 1 + 2 / (1 - 2 * ε) * |y| :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  rw [abs_mul]
  refine (mul_le_mul hc h2 (abs_nonneg _) (abs_nonneg _)).trans (le_of_eq ?_)
  rw [← sq_abs y]; ring

/-- Integral from `0` of a function bounded by `a |y| + b y²`. -/
private lemma abs_integral_le_of_abs_le {f : ℝ → ℝ} {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ y, |y| ≤ |x| → |f y| ≤ a * |y| + b * y ^ 2) :
    |∫ y in (0 : ℝ)..x, f y| ≤ a * x ^ 2 / 2 + b * |x| ^ 3 / 3 := by
  have hg : Continuous fun y : ℝ ↦ a * |y| + b * y ^ 2 := by fun_prop
  have h1 : |∫ y in (0 : ℝ)..x, f y| ≤ |∫ y in (0 : ℝ)..x, (a * |y| + b * y ^ 2)| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_abs_of_norm_le
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun y hy ↦ ?_)
      (hg.intervalIntegrable _ _)
    have := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hy)
    simp only [sub_zero] at this
    exact h y this
  have h2 : ∀ z : ℝ, 0 ≤ z →
      ∫ y in (0 : ℝ)..z, (a * |y| + b * y ^ 2) = a * z ^ 2 / 2 + b * z ^ 3 / 3 := by
    intro z hz
    have : ∫ y in (0 : ℝ)..z, (a * |y| + b * y ^ 2) = ∫ y in (0 : ℝ)..z, (a * y + b * y ^ 2) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hz] at hy
        simp only [abs_of_nonneg hy.1]
    rw [this, intervalIntegral.integral_add ((by fun_prop : Continuous fun y : ℝ ↦
      a * y).intervalIntegrable _ _) ((by fun_prop : Continuous fun y : ℝ ↦
      b * y ^ 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    push_cast
    ring
  refine h1.trans (le_of_eq ?_)
  rcases le_total 0 x with hx | hx
  · rw [h2 x hx, abs_of_nonneg hx, abs_of_nonneg (by positivity)]
  · have hx' : 0 ≤ -x := neg_nonneg.2 hx
    have heven := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -x)
      fun y : ℝ ↦ a * |y| + b * y ^ 2
    simp only [abs_neg, neg_sq, neg_neg, neg_zero] at heven
    rw [intervalIntegral.integral_symm, abs_neg, ← heven, h2 _ hx', abs_of_nonpos hx, neg_sq,
      abs_of_nonneg (by positivity)]

/-- `|cos πy - 1| ≤ π² y² / 2`. -/
private lemma abs_cos_sub_one_le (y : ℝ) :
    |Real.cos (Real.pi * y) - 1| ≤ Real.pi ^ 2 / 2 * y ^ 2 := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one _))]
  have := Real.one_sub_sq_div_two_le_cos (x := Real.pi * y)
  rw [mul_pow] at this
  linarith

/-- The `n`-th term of `Q` between two points: `a_{k,n} α + β⁺ + β⁻`. -/
private lemma integral_qTerm_eq (k n : ℕ) {u v ε : ℝ} (hε : ε < 1 / 2) (hu : |u| ≤ ε)
    (hv : |v| ≤ ε) :
    ∫ y in u..v, qTerm k n y =
      matA k n * (∫ y in u..v, (Real.cos (Real.pi * y) - 1)) +
        ((∫ y in u..v, y * Real.cos (Real.pi * y) /
            ((node n + ((k : ℝ) + 1)) * (node n + ((k : ℝ) + 1) - y))) +
          ∫ y in u..v, y * Real.cos (Real.pi * y) /
            ((node n - ((k : ℝ) + 1)) * (node n - ((k : ℝ) + 1) - y))) := by
  have hp := half_le_abs_node_add n k
  have hm := half_le_abs_node_sub n k
  have hα : IntervalIntegrable (fun y ↦ Real.cos (Real.pi * y) - 1) MeasureTheory.volume u v :=
    (by fun_prop : Continuous fun y ↦ Real.cos (Real.pi * y) - 1).intervalIntegrable _ _
  have hβp := intervalIntegrable_rem hp hε hu hv
  have hβm := intervalIntegrable_rem hm hε hu hv
  rw [← intervalIntegral.integral_add hβp hβm, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hα.const_mul _) (hβp.add hβm)]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  have hy' := abs_le_of_mem_uIcc hu hv hy
  have key : ∀ T : ℝ, 1 / 2 ≤ |T| → Real.cos (Real.pi * y) / (T - y) - 1 / T =
      1 / T * (Real.cos (Real.pi * y) - 1) + y * Real.cos (Real.pi * y) / (T * (T - y)) := by
    intro T hT
    have hT0 : T ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hT)
    have hd := sub_ne_zero_of_small hT hε hy'
    field_simp
    ring
  rw [qTerm_eq, key _ hp, key _ hm, matA_eq]
  ring

/-- If both remainders `β^±` are at most `c / T²`, then the term of `Q` differs from
`a_{k,n} α` by at most `d_{n,k} c`. -/
private lemma abs_integral_qTerm_sub_le (k n : ℕ) {u v ε c : ℝ} (hε : ε < 1 / 2) (hu : |u| ≤ ε)
    (hv : |v| ≤ ε) (h : ∀ T : ℝ, 1 / 2 ≤ |T| →
      |∫ y in u..v, y * Real.cos (Real.pi * y) / (T * (T - y))| ≤ 1 / T ^ 2 * c) :
    |(∫ y in u..v, qTerm k n y) - matA k n * ∫ y in u..v, (Real.cos (Real.pi * y) - 1)| ≤
      matD k n * c := by
  rw [integral_qTerm_eq k n hε hu hv, add_sub_cancel_left, matD, add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (h _ (half_le_abs_node_add n k)) (h _ (half_le_abs_node_sub n k)))

/-- The common part of the two steps: rows `a_{k,n} α_n + r_{k,n}` with `|r| ≤ D q`. -/
private lemma assembly (α q : L2Seq) {r t : ℕ → ℕ → ℝ}
    (ht : ∀ k n, t k n = matA k n * α n + r k n) (hr : ∀ k n, |r k n| ≤ matD k n * |q n|) :
    (∀ k, Summable (t k)) ∧ Memℓp (fun k ↦ ∑' n, t k n) 2 ∧
      ∀ B : L2Seq →L[ℝ] L2Seq, HasMatrix B matB →
        ‖B (toL2 fun k ↦ ∑' n, t k n)‖ ≤
          ‖α‖ + (2 * √2)⁻¹ * ((1 / 2 + Real.pi ^ 2) * ‖q‖) := by
  obtain ⟨A, B', hA, hB', -, hBA⟩ := proposition1
  obtain ⟨D, hD, hDn⟩ := exists_hasMatrix_matD
  obtain ⟨p, hp, hpn⟩ := exists_of_abs_le (f := fun n ↦ |q n|) zero_le_one q
    fun n ↦ by rw [abs_abs, one_mul]
  rw [one_mul] at hpn
  have hDp : ∀ k, HasSum (fun n ↦ matD k n * |q n|) (D p k) := fun k ↦ by
    have := hD p k
    rwa [hp] at this
  have hrs : ∀ k, Summable (r k) := fun k ↦
    Summable.of_norm_bounded (hDp k).summable fun n ↦ by
      rw [Real.norm_eq_abs]; exact hr k n
  have htsum : ∀ k, HasSum (t k) (A α k + ∑' n, r k n) := fun k ↦
    ((hA α k).add (hrs k).hasSum).congr_fun fun n ↦ ht k n
  have hρ : ∀ k, |∑' n, r k n| ≤ 1 * |D p k| := fun k ↦ by
    rw [one_mul]
    refine le_trans ?_ (le_abs_self _)
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hDp k) fun n ↦ by rw [Real.norm_eq_abs]; exact hr k n
  obtain ⟨ρ, hρe, hρn⟩ := exists_of_abs_le zero_le_one (D p) hρ
  rw [one_mul] at hρn
  have hg : (fun k ↦ ∑' n, t k n) = ⇑(A α + ρ) := by
    funext k
    rw [(htsum k).tsum_eq, lp.coeFn_add, Pi.add_apply, hρe]
  have hmem : Memℓp (fun k ↦ ∑' n, t k n) 2 := by
    rw [hg]; exact lp.memℓp _
  refine ⟨fun k ↦ (htsum k).summable, hmem, fun B hB ↦ ?_⟩
  obtain rfl := HasMatrix.unique hB hB'
  have hto : toL2 (fun k ↦ ∑' n, t k n) = A α + ρ := lp.ext ((coeFn_toL2 hmem).trans hg)
  have hBAα : B (A α) = α := by
    simpa using DFunLike.congr_fun hBA α
  rw [hto, map_add, hBAα]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (hB.norm_apply_le ρ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact hρn.trans ((hDn p).trans (mul_le_mul_of_nonneg_left hpn (by positivity)))

/-- Step 1: `|α_n| ≤ (π²/6) ε² |ξ_n|` if `|ξ_n| ≤ ε`. -/
private lemma abs_integral_cos_sub_one_le {x ε : ℝ} (hx : |x| ≤ ε) :
    |∫ y in (0 : ℝ)..x, (Real.cos (Real.pi * y) - 1)| ≤ Real.pi ^ 2 / 6 * ε ^ 2 * |x| := by
  refine (abs_integral_le_of_abs_le (a := 0) (b := Real.pi ^ 2 / 2) le_rfl (by positivity)
    fun y _ ↦ by rw [zero_mul, zero_add]; exact abs_cos_sub_one_le y).trans ?_
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h3 : |x| ^ 3 ≤ ε ^ 2 * |x| := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 6)
  linarith

/-- Step 1: `|β^±| ≤ c(ε) ξ_n² / T²` if `|ξ_n| ≤ ε < 1/2`. -/
private lemma abs_integral_rem_le {T x ε : ℝ} (hT : 1 / 2 ≤ |T|) (hε : ε < 1 / 2)
    (hx : |x| ≤ ε) :
    |∫ y in (0 : ℝ)..x, y * Real.cos (Real.pi * y) / (T * (T - y))| ≤
      1 / T ^ 2 * (cEps ε * x ^ 2) := by
  have hx' : |x| < 1 / 2 := hx.trans_lt hε
  have h1x : 0 < 1 - 2 * |x| := by linarith
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hx
  refine (abs_integral_le_of_abs_le (a := 1 / T ^ 2)
    (b := 1 / T ^ 2 * (2 / (1 - 2 * |x|))) (by positivity) (by positivity) fun y hy ↦
      (abs_rem_le hT hx' hy).trans (le_of_eq (by ring))).trans ?_
  have hmono : 2 * |x| / (3 * (1 - 2 * |x|)) ≤ 2 * ε / (3 * (1 - 2 * ε)) := by gcongr
  have key : x ^ 2 / 2 + 2 / (1 - 2 * |x|) * |x| ^ 3 / 3 ≤ cEps ε * x ^ 2 := by
    have e : 2 / (1 - 2 * |x|) * |x| ^ 3 / 3 = 2 * |x| / (3 * (1 - 2 * |x|)) * x ^ 2 := by
      rw [← sq_abs x]; field_simp
    rw [e, cEps, add_mul]
    exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hmono (sq_nonneg _))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left key (by positivity))

/-- Step 1: convergence, square summability and the bound, together. -/
private lemma step_one {ξ : L2Seq} (hξ : ‖ξ‖ < 1 / 2) :
    (∀ k, Summable fun n ↦ ∫ y in (0 : ℝ)..ξ n, qTerm k n y) ∧
      Memℓp (fun k ↦ ∑' n, ∫ y in (0 : ℝ)..ξ n, qTerm k n y) 2 ∧
      ∀ B : L2Seq →L[ℝ] L2Seq, HasMatrix B matB →
        ‖B (toL2 fun k ↦ ∑' n, ∫ y in (0 : ℝ)..ξ n, qTerm k n y)‖ ≤ (Real.pi ^ 2 / 6 * ‖ξ‖ +
          3 / √2 * cEps ‖ξ‖ * (Real.pi ^ 2 / 6 + 1 / 12)) * ‖ξ‖ ^ 2 := by
  have hb := abs_apply_le_norm ξ
  set ε := ‖ξ‖
  have hε0 : 0 ≤ ε := norm_nonneg _
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hc : 0 ≤ cEps ε := by unfold cEps; positivity
  obtain ⟨α, hαe, hαn⟩ := exists_of_abs_le (by positivity) ξ
    fun n ↦ abs_integral_cos_sub_one_le (hb n)
  have hq : ∀ n, |cEps ε * ξ n ^ 2| ≤ cEps ε * ε * |ξ n| := fun n ↦ by
    rw [abs_of_nonneg (mul_nonneg hc (sq_nonneg _)), mul_assoc, ← sq_abs, sq (|ξ n|)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb n) (abs_nonneg _)) hc
  obtain ⟨q, hqe, hqn⟩ := exists_of_abs_le (mul_nonneg hc hε0) ξ hq
  have hr : ∀ k n, |(∫ y in (0 : ℝ)..ξ n, qTerm k n y) - matA k n * α n| ≤
      matD k n * |q n| := by
    intro k n
    rw [hαe, hqe]
    refine abs_integral_qTerm_sub_le k n hξ (by simpa using hε0) (hb n) fun T hT ↦ ?_
    rw [abs_of_nonneg (mul_nonneg hc (sq_nonneg (ξ n)))]
    exact abs_integral_rem_le hT hξ (hb n)
  obtain ⟨h1, h2, h3⟩ := assembly α q (t := fun k n ↦ ∫ y in (0 : ℝ)..ξ n, qTerm k n y)
    (r := fun k n ↦ (∫ y in (0 : ℝ)..ξ n, qTerm k n y) - matA k n * α n) (fun k n ↦ by ring) hr
  refine ⟨h1, h2, fun B hB ↦ (h3 B hB).trans ?_⟩
  have e : (2 * √2)⁻¹ * (1 / 2 + Real.pi ^ 2) = 3 / √2 * (Real.pi ^ 2 / 6 + 1 / 12) := by
    have : √2 ≠ 0 := by positivity
    field_simp
    ring
  calc ‖α‖ + (2 * √2)⁻¹ * ((1 / 2 + Real.pi ^ 2) * ‖q‖)
      ≤ Real.pi ^ 2 / 6 * ε ^ 2 * ε +
          (2 * √2)⁻¹ * ((1 / 2 + Real.pi ^ 2) * (cEps ε * ε * ε)) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc (2 * √2)⁻¹, e]; ring

/-- The series that defines `(Q ξ)_k` converges if `ξ ∈ ℓ²` and `‖ξ‖ < 1/2`. -/
theorem hasSum_nonlin {ξ : L2Seq} (hξ : ‖ξ‖ < 1 / 2) (k : ℕ) :
    HasSum (fun n ↦ ∫ y in (0 : ℝ)..ξ n,
      (Real.cos (Real.pi * y) / (node n - y + ((k : ℝ) + 1)) - 1 / (node n + ((k : ℝ) + 1)) +
        (Real.cos (Real.pi * y) / (node n - y - ((k : ℝ) + 1)) - 1 / (node n - ((k : ℝ) + 1)))))
      (nonlin ξ k) :=
  ((step_one hξ).1 k).hasSum

/-- The sequence `Q ξ` is square summable if `‖ξ‖ < 1/2`. -/
theorem memℓp_nonlin {ξ : L2Seq} (hξ : ‖ξ‖ < 1 / 2) : Memℓp (nonlin ξ) 2 :=
  (step_one hξ).2.1

/-- The equation (9): for `‖δ‖ < 1/2`, `δ` is a solution of (8) if and only if `A δ + Q δ = w`. -/
theorem isSolution_iff {A : L2Seq →L[ℝ] L2Seq} (hA : HasMatrix A matA) {δ : L2Seq}
    (hδ : ‖δ‖ < 1 / 2) : IsSolution δ ↔ ∀ k, A δ k + nonlin δ k = rhs k := by
  refine forall_congr' fun k ↦ ?_
  have hsum : HasSum (fun n ↦ ∫ y in (0 : ℝ)..δ n, Real.cos (Real.pi * y) *
      (1 / (node n - y - ((k : ℝ) + 1)) + 1 / (node n - y + ((k : ℝ) + 1))))
      (A δ k + nonlin δ k) := by
    refine ((hA δ k).add (hasSum_nonlin hδ k)).congr_fun fun n ↦ ?_
    change _ = matA k n * δ n + ∫ y in (0 : ℝ)..δ n, qTerm k n y
    have hconst : matA k n * δ n = ∫ _ in (0 : ℝ)..δ n, matA k n := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [hconst, ← intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegrable_qTerm k n hδ (by simp) (abs_apply_le_norm δ n))]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [qTerm, matA_eq]
    ring
  exact ⟨fun h ↦ hsum.unique h, fun h ↦ h ▸ hsum⟩

/-- The estimate of Step 1: with `ε = ‖ξ‖`,
`‖B Q ξ‖ ≤ (ζ(2) ε + (3/√2) c(ε) (ζ(2) + 1/12)) ε²`. -/
theorem norm_apply_nonlin_le {B : L2Seq →L[ℝ] L2Seq} (hB : HasMatrix B matB) {ξ : L2Seq}
    (hξ : ‖ξ‖ < 1 / 2) :
    ‖B (toL2 (nonlin ξ))‖ ≤ (Real.pi ^ 2 / 6 * ‖ξ‖ +
      3 / √2 * cEps ‖ξ‖ * (Real.pi ^ 2 / 6 + 1 / 12)) * ‖ξ‖ ^ 2 :=
  (step_one hξ).2.2 B hB

/-- Step 2: `|α_n| ≤ (π² ε² / 2) |v - u|` for the integral from `u` to `v`, `|u|, |v| ≤ ε`. -/
private lemma abs_integral_cos_sub_one_sub_le {u v ε : ℝ} (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
    |∫ y in u..v, (Real.cos (Real.pi * y) - 1)| ≤ Real.pi ^ 2 * ε ^ 2 / 2 * |v - u| := by
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
  have hy' := abs_le_of_mem_uIcc hu hv (Set.uIoc_subset_uIcc hy)
  rw [Real.norm_eq_abs]
  refine (abs_cos_sub_one_le y).trans ?_
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hy' 2
  rw [sq_abs] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 2)
  linarith

/-- Step 2: `|β^±| ≤ (ε + 2ε²/(1-2ε)) |v - u| / T²` for the integral from `u` to `v`. -/
private lemma abs_integral_rem_sub_le {T u v ε : ℝ} (hT : 1 / 2 ≤ |T|) (hε : ε < 1 / 2)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
    |∫ y in u..v, y * Real.cos (Real.pi * y) / (T * (T - y))| ≤
      1 / T ^ 2 * ((ε + 2 * ε ^ 2 / (1 - 2 * ε)) * |v - u|) := by
  have h12 : 0 < 1 - 2 * ε := by linarith
  rw [← mul_assoc, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
  have hy' := abs_le_of_mem_uIcc hu hv (Set.uIoc_subset_uIcc hy)
  rw [Real.norm_eq_abs]
  refine (abs_rem_le hT hε hy').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hy' 2
  rw [sq_abs] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / (1 - 2 * ε))
  rw [mul_div_right_comm]
  linarith

/-- The series of the integrals from `η_n` to `ξ_n` is `(Q ξ)_k - (Q η)_k`. -/
private lemma tsum_integral_qTerm_eq_sub {ξ η : L2Seq} (hξ : ‖ξ‖ < 1 / 2) (hη : ‖η‖ < 1 / 2)
    (k : ℕ) : ∑' n, ∫ y in η n..ξ n, qTerm k n y = nonlin ξ k - nonlin η k := by
  refine (((hasSum_nonlin hξ k).sub (hasSum_nonlin hη k)).congr_fun fun n ↦ ?_).tsum_eq
  exact (intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_qTerm k n hξ (by simp) (abs_apply_le_norm ξ n))
    (intervalIntegrable_qTerm k n hη (by simp) (abs_apply_le_norm η n))).symm

/-- The estimate of Step 2, for `‖ξ‖, ‖η‖ ≤ ε < 1/2`. -/
theorem norm_apply_nonlin_sub_le {B : L2Seq →L[ℝ] L2Seq} (hB : HasMatrix B matB) {ξ η : L2Seq}
    {ε : ℝ} (hε : ε < 1 / 2) (hξ : ‖ξ‖ ≤ ε) (hη : ‖η‖ ≤ ε) :
    ‖B (toL2 (nonlin ξ)) - B (toL2 (nonlin η))‖ ≤
      (Real.pi ^ 2 * ε ^ 2 / 2 + (1 / 2 + Real.pi ^ 2) / (2 * √2) *
        (ε + 2 * ε ^ 2 / (1 - 2 * ε))) * ‖ξ - η‖ := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hξ
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hbx : ∀ n, |ξ n| ≤ ε := fun n ↦ (abs_apply_le_norm ξ n).trans hξ
  have hby : ∀ n, |η n| ≤ ε := fun n ↦ (abs_apply_le_norm η n).trans hη
  set c := ε + 2 * ε ^ 2 / (1 - 2 * ε)
  have hc : 0 ≤ c := by positivity
  have hdiff : ∀ n, (ξ - η) n = ξ n - η n := fun n ↦ by rw [lp.coeFn_sub, Pi.sub_apply]
  obtain ⟨α, hαe, hαn⟩ := exists_of_abs_le
    (f := fun n ↦ ∫ y in η n..ξ n, (Real.cos (Real.pi * y) - 1))
    (C := Real.pi ^ 2 * ε ^ 2 / 2) (by positivity) (ξ - η)
    fun n ↦ by rw [hdiff]; exact abs_integral_cos_sub_one_sub_le (hby n) (hbx n)
  obtain ⟨q, hqe, hqn⟩ := exists_of_abs_le (f := fun n ↦ c * (ξ - η) n) hc (ξ - η)
    fun n ↦ by rw [abs_mul, abs_of_nonneg hc]
  have hr : ∀ k n, |(∫ y in η n..ξ n, qTerm k n y) - matA k n * α n| ≤ matD k n * |q n| := by
    intro k n
    rw [hαe, hqe]
    refine abs_integral_qTerm_sub_le k n hε (hby n) (hbx n) fun T hT ↦ ?_
    rw [abs_mul, abs_of_nonneg hc, hdiff]
    exact abs_integral_rem_sub_le hT hε (hby n) (hbx n)
  obtain ⟨-, -, h3⟩ := assembly α q (t := fun k n ↦ ∫ y in η n..ξ n, qTerm k n y)
    (r := fun k n ↦ (∫ y in η n..ξ n, qTerm k n y) - matA k n * α n) (fun k n ↦ by ring) hr
  have hξ' : ‖ξ‖ < 1 / 2 := hξ.trans_lt hε
  have hη' : ‖η‖ < 1 / 2 := hη.trans_lt hε
  have hto : toL2 (fun k ↦ ∑' n, ∫ y in η n..ξ n, qTerm k n y) =
      toL2 (nonlin ξ) - toL2 (nonlin η) := by
    have h1 := memℓp_nonlin hξ'
    have h2 := memℓp_nonlin hη'
    rw [funext (tsum_integral_qTerm_eq_sub hξ' hη')]
    refine lp.ext ?_
    rw [lp.coeFn_sub, coeFn_toL2 h1, coeFn_toL2 h2]
    exact coeFn_toL2 (h1.sub h2)
  have h := h3 B hB
  rw [hto, map_sub] at h
  refine h.trans ?_
  calc ‖α‖ + (2 * √2)⁻¹ * ((1 / 2 + Real.pi ^ 2) * ‖q‖)
      ≤ Real.pi ^ 2 * ε ^ 2 / 2 * ‖ξ - η‖ +
          (2 * √2)⁻¹ * ((1 / 2 + Real.pi ^ 2) * (c * ‖ξ - η‖)) := by
        gcongr
    _ = _ := by ring

end HB
