/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.Nonlinear
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 4, Theorem 3 and Theorem 2

This file proves Lemma 4 of the paper (`‖B w‖ ≤ 0.088`), Theorem 3 (the map
`G x = -B Q(x + B w)` maps the ball `K` into itself and is a contraction with constant `0.73`), the
convergence of the iteration and Theorem 2 (equation (8) has a solution `δ` with `‖δ‖ ≤ 0.13`).
Module document: `blueprint/M05_FixedPoint.md`.

For Lemma 4 the integral which defines `w_k` is symmetrized, `x ↦ -x`. Then `w_k ≤ w_1 / k²`
holds pointwise, so `‖w‖ ≤ ζ(4)^{1/2} w_1`, and `w_1 ≤ 0.748 / π` follows from polynomial bounds
of the two factors of the integrand. Theorem 3 is the numerical evaluation of the two estimates of
`HormanderBernhardsson.Nonlinear` at `ε = 0.13`. Theorem 2 is Banach's fixed point theorem on `K`.
-/

public section

open Filter Topology Set

namespace HB

open scoped Nat

/-! ### The sequence `w` -/

/-- The Taylor polynomial of degree `8` of the cosine is an upper bound, for `x² ≤ 12`. -/
private lemma cos_le_sum_range_five {x : ℝ} (hx : x ^ 2 ≤ 12) :
    Real.cos x ≤ ∑ k ∈ Finset.range 5, (-1) ^ k * (x ^ (2 * k) / (2 * k) !) := by
  set g : ℕ → ℝ := fun n ↦ x ^ (2 * (n + 1)) / (2 * (n + 1)) ! with hg
  have hanti : Antitone g := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h12 : (12 : ℝ) ≤ (2 * n + 4) * (2 * n + 3) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have e : g (n + 1) = g n * (x ^ 2 / ((2 * n + 4) * (2 * n + 3))) := by
      simp only [hg]
      rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ, pow_succ, pow_succ]
      push_cast
      field_simp
      ring
    rw [e]
    refine mul_le_of_le_one_right ?_ ((div_le_one (by positivity)).2 (hx.trans h12))
    exact div_nonneg ((even_two_mul _).pow_nonneg x) (by positivity)
  have hsum : HasSum (fun n ↦ (-1) ^ n * g n) (1 - Real.cos x) := by
    have h := ((hasSum_nat_add_iff' 1).2 (Real.hasSum_cos x)).neg
    rw [Finset.sum_range_one, pow_zero, one_mul, mul_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, neg_sub] at h
    refine h.congr_fun fun n ↦ ?_
    simp only [hg, pow_succ]
    ring
  have h := hanti.alternating_series_le_tendsto hsum.tendsto_sum_nat 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hg] at h ⊢
  norm_num [Nat.factorial] at h ⊢
  linarith

/-- `1 / (x - K)² + 1 / (-x - K)² = 2 (x² + K²) / (K² - x²)²`. -/
private lemma one_div_sq_add_one_div_sq {K x : ℝ} (h1 : x - K ≠ 0) (h2 : -x - K ≠ 0) :
    1 / (x - K) ^ 2 + 1 / (-x - K) ^ 2 = 2 * (x ^ 2 + K ^ 2) / (K ^ 2 - x ^ 2) ^ 2 := by
  have h3 : K ^ 2 - x ^ 2 ≠ 0 := by
    rw [show K ^ 2 - x ^ 2 = (x - K) * (-x - K) by ring]
    exact mul_ne_zero h1 h2
  rw [div_add_div _ _ (pow_ne_zero 2 h1) (pow_ne_zero 2 h2),
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)) (pow_ne_zero 2 h3)]
  ring

/-- The symmetrized integrand of `w_k`, with `K = k`. -/
private noncomputable def kern (K x : ℝ) : ℝ :=
  Real.cos (Real.pi * x) * (1 / (x - K) ^ 2 + 1 / (-x - K) ^ 2)

private lemma cos_pi_mul_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ Real.cos (Real.pi * x) := by
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have := mul_nonneg Real.pi_pos.le hx.1
    linarith [Real.pi_pos]
  · have := mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le
    linarith

private lemma continuousOn_kern {K : ℝ} (hK : 1 ≤ K) : ContinuousOn (kern K) (Icc 0 (1 / 2)) := by
  refine (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (ContinuousOn.add ?_ ?_)
  · exact continuousOn_const.div (by fun_prop) fun x hx ↦
      pow_ne_zero _ (by linarith [hx.2])
  · exact continuousOn_const.div (by fun_prop) fun x hx ↦
      pow_ne_zero _ (by linarith [hx.1])

private lemma intervalIntegrable_kern {K : ℝ} (hK : 1 ≤ K) :
    IntervalIntegrable (kern K) MeasureTheory.volume 0 (1 / 2) :=
  (continuousOn_kern hK).intervalIntegrable_of_Icc (by norm_num)

private lemma rhs_eq (k : ℕ) :
    rhs k = 1 / Real.pi * ∫ x in (0 : ℝ)..(1 / 2), kern ((k : ℝ) + 1) x := by
  have : (1 : ℝ) ≤ (k : ℝ) + 1 := by simp
  set f : ℝ → ℝ := fun x ↦ Real.cos (Real.pi * x) / (x - ((k : ℝ) + 1)) ^ 2 with hf
  have hc : ContinuousOn f (Icc (-(1 / 2)) (1 / 2)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
      (by fun_prop) fun x hx ↦ pow_ne_zero _ (by linarith [hx.2])
  have h1 : IntervalIntegrable f MeasureTheory.volume (-(1 / 2)) 0 :=
    (hc.mono (Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have h2 : IntervalIntegrable f MeasureTheory.volume 0 (1 / 2) :=
    (hc.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (by norm_num)
  have h3 : IntervalIntegrable (fun x ↦ f (-x)) MeasureTheory.volume 0 (1 / 2) :=
    (hc.comp continuous_neg.continuousOn fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩).intervalIntegrable_of_Icc (by norm_num)
  have h4 : ∫ x in (-(1 / 2) : ℝ)..0, f x = ∫ x in (0 : ℝ)..(1 / 2), f (-x) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  change 1 / Real.pi * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, h4,
    ← intervalIntegral.integral_add h3 h2]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [hf, kern, mul_neg, Real.cos_neg]
  ring

private lemma kern_nonneg (K : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : 0 ≤ kern K x :=
  mul_nonneg (cos_pi_mul_nonneg hx) (by positivity)

private lemma kern_le {K x : ℝ} (hK : 1 ≤ K) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    kern K x ≤ kern 1 x / K ^ 2 := by
  have : 0 < K := by linarith
  have h1 : x - K ≠ 0 := by linarith [hx.2]
  have h2 : -x - K ≠ 0 := by linarith [hx.1]
  have h3 : x - 1 ≠ 0 := by linarith [hx.2]
  have h4 : -x - 1 ≠ 0 := by linarith [hx.1]
  have h5 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h6 : 0 < K ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  unfold kern
  rw [one_div_sq_add_one_div_sq h1 h2, one_div_sq_add_one_div_sq h3 h4, one_pow,
    mul_div_assoc (Real.cos (Real.pi * x))]
  refine mul_le_mul_of_nonneg_left ?_ (cos_pi_mul_nonneg hx)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  set s := x ^ 2 / K ^ 2 with hs
  have hxs : x ^ 2 = s * K ^ 2 := by rw [hs]; field_simp
  have : 0 ≤ s := by positivity
  have hsu : s ≤ x ^ 2 := div_le_self (sq_nonneg x) (one_le_pow₀ hK)
  have key : (s + 1) * (1 - x ^ 2) ^ 2 ≤ (x ^ 2 + 1) * (1 - s) ^ 2 := by
    refine mul_le_mul (by linarith) ?_ (sq_nonneg _) (by positivity)
    exact pow_le_pow_left₀ h5.le (by linarith) 2
  calc 2 * (x ^ 2 + K ^ 2) * ((1 - x ^ 2) ^ 2 * K ^ 2)
      = 2 * K ^ 4 * ((s + 1) * (1 - x ^ 2) ^ 2) := by
        linear_combination (2 * (1 - x ^ 2) ^ 2 * K ^ 2) * hxs
    _ ≤ 2 * K ^ 4 * ((x ^ 2 + 1) * (1 - s) ^ 2) := by gcongr
    _ = 2 * (x ^ 2 + 1) * (K ^ 2 - x ^ 2) ^ 2 := by
        rw [show K ^ 2 - x ^ 2 = (1 - s) * K ^ 2 by linear_combination -hxs]
        ring

private lemma rhs_nonneg (k : ℕ) : 0 ≤ rhs k := by
  rw [rhs_eq]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ kern_nonneg _ hx)

/-- `w_k ≤ w_1 / k²`. -/
private lemma rhs_le (k : ℕ) : rhs k ≤ rhs 0 / ((k : ℝ) + 1) ^ 2 := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by simp
  rw [rhs_eq, rhs_eq 0, Nat.cast_zero, zero_add, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← intervalIntegral.integral_div]
  exact intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_kern hk)
    ((intervalIntegrable_kern le_rfl).div_const _) fun x hx ↦ kern_le hk hx

private lemma rhs_sq_le (k : ℕ) : rhs k ^ 2 ≤ rhs 0 ^ 2 * (1 / ((k : ℝ) + 1) ^ 4) := by
  refine (pow_le_pow_left₀ (rhs_nonneg k) (rhs_le k) 2).trans_eq ?_
  rw [div_pow, ← pow_mul, mul_one_div]

private lemma hasSum_one_div_succ_pow_four :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 4) (Real.pi ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
  simpa using h

/-- The integral of the polynomial that bounds the integrand of `w_1`. -/
private lemma integral_poly_le :
    ∫ x in (0 : ℝ)..(1 / 2), 2 * ((1 + 3 * x ^ 2 + 5 * x ^ 4 + 7 * x ^ 6 + 13 * x ^ 8) *
      ∑ k ∈ Finset.range 5, (-1) ^ k * ((3.1415 * x) ^ (2 * k) / (2 * k) !)) ≤ 0.748 := by
  set a : Fin 5 → ℝ := ![1, 3, 5, 7, 13] with ha
  have e : ∀ x : ℝ, 2 * ((1 + 3 * x ^ 2 + 5 * x ^ 4 + 7 * x ^ 6 + 13 * x ^ 8) *
      ∑ k ∈ Finset.range 5, (-1) ^ k * ((3.1415 * x) ^ (2 * k) / (2 * k) !)) = ∑ i : Fin 5,
        ∑ j : Fin 5,
        (2 * a i * ((-1) ^ (j : ℕ) * (3.1415 ^ (2 * (j : ℕ)) / (2 * (j : ℕ))!))) *
          x ^ (2 * (i : ℕ) + 2 * (j : ℕ)) := by
    intro x
    have e1 : 1 + 3 * x ^ 2 + 5 * x ^ 4 + 7 * x ^ 6 + 13 * x ^ 8 =
        ∑ i : Fin 5, a i * x ^ (2 * (i : ℕ)) := by
      simp [Fin.sum_univ_five, ha]
    rw [e1, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, pow_add]
    ring
  simp_rw [e]
  have hint : ∀ (c : ℝ) (m : ℕ),
      IntervalIntegrable (fun x : ℝ ↦ c * x ^ m) MeasureTheory.volume 0 (1 / 2) :=
    fun c m ↦ (continuous_const.mul (continuous_pow m)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun j _ ↦ hint _ _]
  rw [Finset.sum_congr rfl fun i _ ↦
    intervalIntegral.integral_finsetSum (s := Finset.univ) fun j _ ↦ hint _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [Fin.sum_univ_five, ha]
  norm_num [Nat.factorial]

/-- `w_1 ≤ 0.748 / π`. -/
private lemma rhs_zero_le : rhs 0 ≤ 0.748 / Real.pi := by
  rw [rhs_eq, Nat.cast_zero, zero_add, one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  refine le_trans ?_ integral_poly_le
  refine intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_kern le_rfl)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x hx ↦ ?_
  have hx0 := hx.1
  have h3 : x - 1 ≠ 0 := by linarith [hx.2]
  have h4 : -x - 1 ≠ 0 := by linarith
  have h5 : 0 < 1 - x ^ 2 := by nlinarith [hx.2]
  have e2 : 1 / (x - 1) ^ 2 + 1 / (-x - 1) ^ 2 = 2 * ((x ^ 2 + 1) / (1 - x ^ 2) ^ 2) := by
    rw [one_div_sq_add_one_div_sq h3 h4, one_pow, mul_div_assoc]
  have hP : (x ^ 2 + 1) / (1 - x ^ 2) ^ 2 ≤
      1 + 3 * x ^ 2 + 5 * x ^ 4 + 7 * x ^ 6 + 13 * x ^ 8 := by
    rw [div_le_iff₀ (by positivity)]
    have hu : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.2]
    have e3 : (1 + 3 * x ^ 2 + 5 * x ^ 4 + 7 * x ^ 6 + 13 * x ^ 8) * (1 - x ^ 2) ^ 2 -
        (x ^ 2 + 1) = (x ^ 2) ^ 4 * (4 - 19 * x ^ 2 + 13 * (x ^ 2) ^ 2) := by ring
    rw [← sub_nonneg, e3]
    exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg (x ^ 2)])
  have hC : Real.cos (Real.pi * x) ≤
      ∑ k ∈ Finset.range 5, (-1) ^ k * ((3.1415 * x) ^ (2 * k) / (2 * k) !) := by
    have h1 : Real.cos (Real.pi * x) ≤ Real.cos (3.1415 * x) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · nlinarith [Real.pi_pos, hx.2]
      · exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d4]) hx0
    exact h1.trans (cos_le_sum_range_five (by nlinarith [hx.2]))
  have hC0 := cos_pi_mul_nonneg hx
  unfold kern
  rw [e2]
  calc Real.cos (Real.pi * x) * (2 * ((x ^ 2 + 1) / (1 - x ^ 2) ^ 2))
      = 2 * ((x ^ 2 + 1) / (1 - x ^ 2) ^ 2 * Real.cos (Real.pi * x)) := by ring
    _ ≤ _ := by
      gcongr

/-- The sequence `w` is in `ℓ²`. -/
theorem memℓp_rhs : Memℓp rhs 2 :=
  TauCeti.memℓp_two_iff_summable_sq.2 <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) rhs_sq_le
    (hasSum_one_div_succ_pow_four.summable.mul_left (rhs 0 ^ 2))

private lemma pi_sq_le : Real.pi ^ 2 ≤ 9.8697 := by nlinarith [Real.pi_lt_d6, Real.pi_pos]

private lemma zero_mem_ballK : (0 : L2Seq) ∈ ballK := by
  change ‖(0 : L2Seq)‖ ≤ 0.042
  rw [norm_zero]
  norm_num

/-- **Lemma 4.** `‖B w‖ ≤ 0.088`. -/
theorem lemma4 {B : L2Seq →L[ℝ] L2Seq} (hB : HasMatrix B matB) {w : L2Seq}
    (hw : ∀ k, w k = rhs k) : ‖B w‖ ≤ 0.088 := by
  have hw2 : ‖w‖ ^ 2 ≤ rhs 0 ^ 2 * (Real.pi ^ 4 / 90) := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_sq_l2 w) (hasSum_one_div_succ_pow_four.mul_left _)
    rw [hw]
    exact rhs_sq_le k
  have hw3 : ‖w‖ ≤ 0.2478 := by
    have h1 : rhs 0 ^ 2 ≤ (0.748 / Real.pi) ^ 2 :=
      pow_le_pow_left₀ (rhs_nonneg 0) rhs_zero_le 2
    have h2 : (0.748 / Real.pi) ^ 2 * (Real.pi ^ 4 / 90) = 0.748 ^ 2 * Real.pi ^ 2 / 90 := by
      field_simp
    refine le_of_sq_le_sq (hw2.trans ?_) (by norm_num)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [h2]
    linarith [pi_sq_le]
  have h2 : (2 * √2)⁻¹ ≤ 0.3536 := by
    have : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [show (0.3536 : ℝ)⁻¹ ≤ 2 * 1.4142 by norm_num]
  refine (hB.norm_apply_le w).trans ?_
  refine (mul_le_mul h2 hw3 (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- **Theorem 3.** `G` maps `K` into itself and `‖G x - G y‖ ≤ 0.73 ‖x - y‖` on `K`. The first part
says that on `K` the map is given by the formula `G x = -B Q(x + B w)`: the sequence `Q(x + B w)` is
in `ℓ²`. -/
theorem theorem3 {B : L2Seq →L[ℝ] L2Seq} (hB : HasMatrix B matB) {w : L2Seq}
    (hw : ∀ k, w k = rhs k) :
    (∀ x ∈ ballK, Memℓp (nonlin (x + B w : L2Seq)) 2) ∧ MapsTo (fixMap B w) ballK ballK ∧
      ∀ x ∈ ballK, ∀ y ∈ ballK, ‖fixMap B w x - fixMap B w y‖ ≤ 0.73 * ‖x - y‖ := by
  have hBw : ‖B w‖ ≤ 0.088 := lemma4 hB hw
  have hball : ∀ x ∈ ballK, ‖x + B w‖ ≤ 0.13 := fun x hx ↦
    (norm_add_le _ _).trans ((add_le_add hx hBw).trans (by norm_num))
  have hmem : ∀ x ∈ ballK, Memℓp (nonlin (x + B w : L2Seq)) 2 := fun x hx ↦
    memℓp_nonlin ((hball x hx).trans_lt (by norm_num))
  have hpi := pi_sq_le
  have hs2 : (1.41421 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨hmem, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h := norm_apply_nonlin_le hB (ξ := x + B w) ((hball x hx).trans_lt (by norm_num))
    change ‖-B (toL2 (nonlin (x + B w : L2Seq)))‖ ≤ 0.042
    rw [norm_neg]
    refine h.trans ?_
    have he := hball x hx
    have he0 := norm_nonneg (x + B w)
    generalize ‖x + B w‖ = e at he he0 ⊢
    have h3 : 3 / √2 ≤ 3 * 0.70711 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hc0 : 0 ≤ cEps e := by
      have : 0 ≤ 2 * e / (3 * (1 - 2 * e)) := div_nonneg (by linarith) (by linarith)
      unfold cEps
      linarith
    have hc : cEps e ≤ 1 / 2 + 2 * 0.13 / (3 * (1 - 2 * 0.13)) := by
      unfold cEps
      gcongr
    refine le_trans (b := (9.8697 / 6 * 0.13 + 3 * 0.70711 *
      (1 / 2 + 2 * 0.13 / (3 * (1 - 2 * 0.13))) * (9.8697 / 6 + 1 / 12)) * 0.13 ^ 2) ?_
      (by norm_num)
    gcongr
  · have h := norm_apply_nonlin_sub_le hB (ξ := x + B w) (η := y + B w) (ε := 0.13)
      (by norm_num) (hball x hx) (hball y hy)
    rw [add_sub_add_right_eq_sub] at h
    change ‖-B (toL2 (nonlin (x + B w : L2Seq))) - -B (toL2 (nonlin (y + B w : L2Seq)))‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h4 : (1 / 2 + Real.pi ^ 2) / (2 * √2) ≤ (1 / 2 + 9.8697) * 0.70711 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    refine le_trans (b := 9.8697 * 0.13 ^ 2 / 2 + (1 / 2 + 9.8697) * 0.70711 / 2 *
      (0.13 + 2 * 0.13 ^ 2 / (1 - 2 * 0.13))) ?_
      (by norm_num)
    gcongr

/-- The map `G` has exactly one fixed point in `K`. -/
theorem existsUnique_fixedPoint {B : L2Seq →L[ℝ] L2Seq} (hB : HasMatrix B matB) {w : L2Seq}
    (hw : ∀ k, w k = rhs k) : ∃! x, x ∈ ballK ∧ fixMap B w x = x := by
  obtain ⟨-, hmap, hlip⟩ := theorem3 hB hw
  have hc : ContractingWith 0.73 (hmap.restrict (fixMap B w) ballK ballK) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact (hlip x x.property y y.property).trans_eq (by norm_num)
  have hclosed : IsClosed ballK := isClosed_le continuous_norm continuous_const
  obtain ⟨x, hx, hfix, -⟩ :=
    hc.exists_fixedPoint' hclosed.isComplete hmap zero_mem_ballK (edist_ne_top _ _)
  refine ⟨x, ⟨hx, hfix⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
  have h := hlip y hy x hx
  rw [hfy, hfix.eq] at h
  have : ‖y - x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- The iteration of the paper converges to the fixed point with the rate `0.73`. -/
theorem norm_iterate_sub_le {B : L2Seq →L[ℝ] L2Seq} (hB : HasMatrix B matB) {w : L2Seq}
    (hw : ∀ k, w k = rhs k) {x : L2Seq} (hx : x ∈ ballK) (hfix : fixMap B w x = x) (m : ℕ) :
    ‖(fixMap B w)^[m] 0 - x‖ ≤ 0.042 * 0.73 ^ m := by
  obtain ⟨-, hmap, hlip⟩ := theorem3 hB hw
  induction m with
  | zero =>
    rw [Function.iterate_zero_apply, zero_sub, norm_neg, pow_zero, mul_one]
    exact hx
  | succ m ih =>
    have h := hlip _ (hmap.iterate m zero_mem_ballK) x hx
    rw [hfix, ← Function.iterate_succ_apply' (fixMap B w)] at h
    refine h.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq ?_)
    ring

/-- The solutions of (8) are the sequences `x + B w`, with `x` a fixed point of `G`. -/
theorem isSolution_add_iff {B : L2Seq →L[ℝ] L2Seq} (hB : HasMatrix B matB) {w : L2Seq}
    (hw : ∀ k, w k = rhs k) {x : L2Seq} (hx : x ∈ ballK) :
    IsSolution (x + B w : L2Seq) ↔ fixMap B w x = x := by
  obtain ⟨A, B', hA, hB', hAB, hBA⟩ := proposition1
  obtain rfl : B' = B := hB'.unique hB
  have hAB' (y : L2Seq) : A (B' y) = y := DFunLike.congr_fun hAB y
  have hBA' (y : L2Seq) : B' (A y) = y := DFunLike.congr_fun hBA y
  have hδ : ‖x + B' w‖ < 1 / 2 :=
    ((norm_add_le _ _).trans (add_le_add hx (lemma4 hB hw))).trans_lt (by norm_num)
  set q : L2Seq := toL2 (nonlin (x + B' w : L2Seq)) with hq
  have hqk : (q : ℕ → ℝ) = nonlin (x + B' w : L2Seq) := by
    rw [hq, coeFn_toL2 (memℓp_nonlin hδ)]
  have h1 : IsSolution (x + B' w : L2Seq) ↔ A x + q = 0 := by
    rw [isSolution_iff hA hδ]
    have h2 : (∀ k, A (x + B' w) k + nonlin (x + B' w : L2Seq) k = rhs k) ↔
        A (x + B' w) + q = w := by
      rw [lp.ext_iff, funext_iff]
      simp only [lp.coeFn_add, Pi.add_apply, hqk, hw]
    rw [h2, map_add, hAB', add_right_comm, add_eq_right]
  rw [h1]
  change A x + q = 0 ↔ -B' q = x
  constructor
  · intro h
    have h' := congrArg B' h
    rw [map_add, hBA', map_zero] at h'
    exact (eq_neg_of_add_eq_zero_left h').symm
  · intro h
    rw [← h, map_neg, hAB', neg_add_cancel]

/-- **Theorem 2.** The equation (8) has a solution `δ` with `‖δ‖ ≤ 0.13`. -/
theorem theorem2 : ∃ δ : L2Seq, IsSolution δ ∧ ‖δ‖ ≤ 0.13 := by
  obtain ⟨-, B, -, hB, -, -⟩ := proposition1
  set w : L2Seq := ⟨rhs, memℓp_rhs⟩
  have hw : ∀ k, w k = rhs k := fun _ ↦ rfl
  obtain ⟨x, ⟨hx, hfix⟩, -⟩ := existsUnique_fixedPoint hB hw
  exact ⟨x + B w, (isSolution_add_iff hB hw hx).2 hfix,
    (norm_add_le _ _).trans ((add_le_add hx (lemma4 hB hw)).trans (by norm_num))⟩

end HB
