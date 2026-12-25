/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.LemmaOne
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The equations (7) and (8)

For `φ ∈ PW^1` of the form (5) with `δ_n = n + 1/2 - t_n` in `ℓ²`, the function `(Φ - Ψ) * φ₂`
vanishes at the positive integers if and only if `δ` solves equation (8) of the paper
(`HasForm.isSolution_iff`), and `φ` is the extremal function if and only if `δ` solves (8)
(`HasForm.isExtremal_iff_isSolution`). This is the step from Theorem 1 to Theorem 2 (Section 2 of
the paper).

The proof: equation (7) of the paper is obtained from the formula for `∫ (Φ - Ψ) f` with
`f(x) = sinc π(k - x)`; it is equivalent to (8) term by term (`isSolution_iff_hasSum_sinc`). For the
second equivalence, `(Φ - Ψ) * φ₂` is even and in `PW²`, so if it vanishes at the positive integers
it is a multiple of `sinc πx` by the interpolation theorem on `ℤ`; then the remark after Lemma 1
applies.

Module document: `blueprint/M10_Equation.md`.

## Implementation notes

Equation (7) of the paper is the right side of `isSolution_iff_hasSum_sinc`; it is equivalent to
(8) for every sequence `δ`. In the Lean integrals, `δ_n` may be so large that a denominator of (8)
vanishes inside the interval; the integrands of (7) and (8) then differ only at finitely many
points.
-/

public section

open Filter Topology PointEval MeasureTheory Set

namespace HB

/-- The integration by parts before (8):
`∫_{-1/2}^{1/2} sinc π(x - k) dx = (-1)^{k+1} / π² ∫_{-1/2}^{1/2} cos πx / (x - k)² dx`, `k ≥ 1`. -/
theorem integral_sinc_sub (k : ℕ) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.sinc (Real.pi * (x - ((k : ℝ) + 1))) =
      (-1) ^ (k + 2) / Real.pi ^ 2 * ∫ x in (-(1 / 2) : ℝ)..(1 / 2),
        Real.cos (Real.pi * x) / (x - ((k : ℝ) + 1)) ^ 2 := by
  have hne : ∀ x ∈ uIcc (-(1 / 2) : ℝ) (1 / 2), x - ((k : ℝ) + 1) ≠ 0 := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have := k.cast_nonneg (α := ℝ)
    exact (by linarith [hx.2] : x - ((k : ℝ) + 1) < 0).ne
  have hpi := Real.pi_ne_zero
  have hi1 : IntervalIntegrable (fun x ↦ Real.sin (Real.pi * x) / (x - ((k : ℝ) + 1))) volume
      (-(1 / 2)) (1 / 2) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hne).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x ↦ Real.cos (Real.pi * x) / (x - ((k : ℝ) + 1)) ^ 2) volume
      (-(1 / 2)) (1 / 2) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx ↦ pow_ne_zero 2 (hne x hx)).intervalIntegrable
  have hparts : -Real.pi * (∫ x in (-(1 / 2) : ℝ)..(1 / 2),
        Real.sin (Real.pi * x) / (x - ((k : ℝ) + 1))) -
      (∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) / (x - ((k : ℝ) + 1)) ^ 2) = 0 := by
    have hd : ∀ x ∈ uIcc (-(1 / 2) : ℝ) (1 / 2),
        HasDerivAt (fun x ↦ Real.cos (Real.pi * x) / (x - ((k : ℝ) + 1)))
          (-Real.pi * (Real.sin (Real.pi * x) / (x - ((k : ℝ) + 1))) -
            Real.cos (Real.pi * x) / (x - ((k : ℝ) + 1)) ^ 2) x := by
      intro x hx
      have h1 := ((hasDerivAt_id x).const_mul Real.pi).cos
      have h2 := (hasDerivAt_id x).sub_const ((k : ℝ) + 1)
      refine (h1.div h2 (hne x hx)).congr_deriv ?_
      have := hne x hx
      simp only [id]
      field_simp
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hi1.const_mul _).sub hi2)
    rw [intervalIntegral.integral_sub (hi1.const_mul _) hi2,
      intervalIntegral.integral_const_mul] at h
    have c1 : Real.cos (Real.pi * (1 / 2)) = 0 := by
      rw [mul_one_div, Real.cos_pi_div_two]
    have c2 : Real.cos (Real.pi * -(1 / 2)) = 0 := by
      rw [mul_neg, Real.cos_neg, c1]
    rw [h, c1, c2, zero_div, zero_div, sub_zero]
  have hsinc : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.sinc (Real.pi * (x - ((k : ℝ) + 1))) =
      (-1) ^ (k + 1) / Real.pi *
        ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.sin (Real.pi * x) / (x - ((k : ℝ) + 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have h0 := hne x hx
    have e : Real.pi * (x - ((k : ℝ) + 1)) = Real.pi * x - (k + 1 : ℕ) * Real.pi := by
      push_cast
      ring
    rw [Real.sinc_of_ne_zero (mul_ne_zero hpi h0)]
    nth_rw 1 [e]
    rw [Real.sin_sub_nat_mul_pi]
    field_simp
  have hS : (∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.sin (Real.pi * x) / (x - ((k : ℝ) + 1))) =
      -(∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) / (x - ((k : ℝ) + 1)) ^ 2) /
        Real.pi := by
    rw [eq_div_iff hpi]
    linarith
  rw [hsinc, hS, pow_succ (-1 : ℝ) (k + 1)]
  ring

/-- The `n`-th term of (7) is, up to the sign `(-1)^{n+k}/π`, the `n`-th term of (8). -/
private lemma integral_sinc_add_sinc (d : ℝ) (n k : ℕ) :
    ∫ x in (node n - d)..node n,
        (Real.sinc (Real.pi * (x - ((k : ℝ) + 1))) + Real.sinc (Real.pi * (x + ((k : ℝ) + 1)))) =
      (-1) ^ (n + k) / Real.pi * ∫ y in (0 : ℝ)..d, Real.cos (Real.pi * y) *
        (1 / (node n - y - ((k : ℝ) + 1)) + 1 / (node n - y + ((k : ℝ) + 1))) := by
  have hpi := Real.pi_ne_zero
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := d)
    (fun x ↦ Real.sinc (Real.pi * (x - ((k : ℝ) + 1))) +
      Real.sinc (Real.pi * (x + ((k : ℝ) + 1)))) (node n)
  rw [sub_zero] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hfin : ({node n - ((k : ℝ) + 1), node n + ((k : ℝ) + 1)} : Set ℝ).Countable :=
    (toFinite _).countable
  filter_upwards [hfin.ae_notMem volume] with y hy _
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
  have h1 : node n - y - ((k : ℝ) + 1) ≠ 0 := fun e ↦ hy.1 (by linarith)
  have h2 : node n - y + ((k : ℝ) + 1) ≠ 0 := fun e ↦ hy.2 (by linarith)
  have s1 : Real.sin (Real.pi * (node n - y - ((k : ℝ) + 1))) =
      (-1) ^ (n + k) * Real.cos (Real.pi * y) := by
    have e : Real.pi * (node n - y - ((k : ℝ) + 1)) =
        Real.pi / 2 - Real.pi * y + n * Real.pi - k * Real.pi := by
      rw [node]
      ring
    rw [e, Real.sin_sub_nat_mul_pi, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub, pow_add]
    ring
  have s2 : Real.sin (Real.pi * (node n - y + ((k : ℝ) + 1))) =
      (-1) ^ (n + k) * Real.cos (Real.pi * y) := by
    have e : Real.pi * (node n - y + ((k : ℝ) + 1)) =
        Real.pi / 2 - Real.pi * y + (n + k + 2 : ℕ) * Real.pi := by
      rw [node]
      push_cast
      ring
    rw [e, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub, pow_add _ (n + k), neg_one_sq,
      mul_one]
  rw [Real.sinc_of_ne_zero (mul_ne_zero hpi h1), Real.sinc_of_ne_zero (mul_ne_zero hpi h2), s1, s2]
  field_simp

/-- The equations (7) and (8) are equivalent, for every sequence `δ`. Equation (7) is
`∫_{-1/2}^{1/2} sinc π(x - k) dx + ∑_{n ≥ 1} (-1)^n ∫_{n + 1/2 - δ_n}^{n + 1/2} (sinc π(x - k) +
sinc π(x + k)) dx = 0` for all `k ≥ 1`. -/
theorem isSolution_iff_hasSum_sinc (δ : ℕ → ℝ) : IsSolution δ ↔ ∀ k : ℕ,
    HasSum (fun n ↦ (-1 : ℝ) ^ (n + 1) * ∫ x in (node n - δ n)..node n,
        (Real.sinc (Real.pi * (x - ((k : ℝ) + 1))) + Real.sinc (Real.pi * (x + ((k : ℝ) + 1)))))
      (-∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.sinc (Real.pi * (x - ((k : ℝ) + 1)))) := by
  refine forall_congr' fun k ↦ ?_
  have hc : (-1 : ℝ) ^ (k + 1) / Real.pi ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) Real.pi_ne_zero
  rw [← hasSum_mul_left_iff hc]
  have hterm : ∀ n, (-1 : ℝ) ^ (n + 1) * (∫ x in (node n - δ n)..node n,
        (Real.sinc (Real.pi * (x - ((k : ℝ) + 1))) + Real.sinc (Real.pi * (x + ((k : ℝ) + 1))))) =
      (-1) ^ (k + 1) / Real.pi * ∫ y in (0 : ℝ)..δ n, Real.cos (Real.pi * y) *
        (1 / (node n - y - ((k : ℝ) + 1)) + 1 / (node n - y + ((k : ℝ) + 1))) := by
    intro n
    have hs : (-1 : ℝ) ^ (n + 1) * (-1) ^ (n + k) = (-1) ^ (k + 1) := by
      have e : n + 1 + (n + k) = 2 * n + (k + 1) := by ring
      rw [← pow_add, e, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [integral_sinc_add_sinc, ← hs]
    ring
  have hval : -(∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.sinc (Real.pi * (x - ((k : ℝ) + 1)))) =
      (-1) ^ (k + 1) / Real.pi * rhs k := by
    rw [integral_sinc_sub, rhs, pow_succ (-1 : ℝ) (k + 1)]
    ring
  simp only [hterm, hval]

/-- With `t_n = n + 1/2 - δ_n`, the function `(Φ - Ψ) * φ₂` vanishes at the positive integers if and
only if `δ` is a solution of (8). -/
theorem HasForm.isSolution_iff {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t) (hφ : φ ∈ PW 1)
    (ht : Memℓp (fun n ↦ t n - node n) 2) :
    IsSolution (fun n ↦ node n - t n) ↔ ∀ k : ℕ,
      ∫ x : ℝ, diffFun φ x * (Real.sinc (Real.pi * (((k : ℝ) + 1) - x)) : ℂ) = 0 := by
  rw [isSolution_iff_hasSum_sinc]
  refine forall_congr' fun k ↦ ?_
  set f : ℝ → ℂ := fun x ↦ (Real.sinc (Real.pi * (((k : ℝ) + 1) - x)) : ℂ) with hf
  have hfc : Continuous f := Complex.continuous_ofReal.comp (by fun_prop)
  have hsym : ∀ x : ℝ, Real.sinc (Real.pi * (((k : ℝ) + 1) - x)) =
      Real.sinc (Real.pi * (x - ((k : ℝ) + 1))) := fun x ↦ by
    rw [← Real.sinc_neg, ← mul_neg, neg_sub]
  obtain ⟨F, hF2, hF⟩ := exists_mem_PW_two_sinc ((k : ℝ) + 1)
  have hFf : ∀ x : ℝ, F x = f x := hF
  have hs : Summable fun n ↦ ∫ x in uIoc (t n) (node n), (‖f x‖ + ‖f (-x)‖) := by
    obtain ⟨C, hC⟩ := exists_tsum_integral_le ht
    simpa only [hFf] using (hC F hF2).1
  have hM := (h.integral_diffFun_mul hφ (tendsto_atTop_of_memℓp ht) hfc hs).2
  have hterm : ∀ n, (-1 : ℂ) ^ (n + 1) * ∫ x in t n..node n, (f x + f (-x)) =
      (((-1 : ℝ) ^ (n + 1) * ∫ x in (node n - (node n - t n))..node n,
        (Real.sinc (Real.pi * (x - ((k : ℝ) + 1))) +
          Real.sinc (Real.pi * (x + ((k : ℝ) + 1)))) : ℝ) : ℂ) := by
    intro n
    rw [sub_sub_cancel, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, ← intervalIntegral.integral_ofReal]
    refine congrArg _ (intervalIntegral.integral_congr fun x _ ↦ ?_)
    have e : Real.sinc (Real.pi * (((k : ℝ) + 1) - -x)) =
        Real.sinc (Real.pi * (x + ((k : ℝ) + 1))) := by
      rw [sub_neg_eq_add, add_comm x]
    simp only [hf, hsym x, e, Complex.ofReal_add]
  have hI : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x =
      ((∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.sinc (Real.pi * (x - ((k : ℝ) + 1))) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp only [hf, hsym x]
  simp only [hterm, hI] at hM
  have hN : (normPow 1 φ : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.2 (h.normPow_pos hφ).ne') two_ne_zero
  rw [← Complex.hasSum_ofReal, Complex.ofReal_neg]
  refine ⟨fun h7 ↦ ?_, fun h0 ↦ ?_⟩
  · have e := sub_eq_neg_self.1 (hM.unique h7)
    exact (mul_eq_zero.1 e).resolve_left hN
  · rwa [h0, mul_zero, zero_sub] at hM

/-- The equivalence of Theorems 1 and 2: a function `φ ∈ PW^1` of the form (5) with
`δ_n = n + 1/2 - t_n` in `ℓ²` is the extremal function if and only if `δ` is a solution of (8). -/
theorem HasForm.isExtremal_iff_isSolution {φ : ℂ → ℂ} {t : ℕ → ℝ} (h : HasForm φ t)
    (hφ : φ ∈ PW 1) (ht : Memℓp (fun n ↦ t n - node n) 2) :
    IsExtremal 1 φ ↔ IsSolution (fun n ↦ node n - t n) := by
  rw [h.isSolution_iff hφ ht]
  constructor
  · intro he k
    have e := Real.sinc_pi_mul_intCast (m := k + 1) (by positivity)
    push_cast at e
    rw [h.conv_eq_of_isExtremal he ht, e, Complex.ofReal_zero]
  · intro h0
    set J : ℝ → ℂ := fun y ↦ ∫ x : ℝ, diffFun φ x * (Real.sinc (Real.pi * (y - x)) : ℂ) with hJ
    have heven : ∀ z : ℂ, φ (-z) = φ z := fun z ↦ by
      have h1 := h.2.2 (-z)
      simp only [neg_sq] at h1
      exact h1.unique (h.2.2 z)
    have hD : ∀ x : ℝ, diffFun φ (-x) = diffFun φ x := fun x ↦ by
      simp only [diffFun, dualFun, squareFun, Complex.ofReal_neg, heven, mul_neg, Real.cos_neg]
    have hJe : ∀ y : ℝ, J (-y) = J y := fun y ↦ by
      simp only [hJ]
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have e : Real.sinc (Real.pi * (-y - -x)) = Real.sinc (Real.pi * (y - x)) := by
        rw [← Real.sinc_neg, ← mul_neg]
        ring_nf
      simp only [hD, e]
    have hpos : ∀ m : ℤ, 0 < m → J m = 0 := fun m hm ↦ by
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = j + 1 := ⟨(m - 1).toNat, by omega⟩
      simpa only [hJ, Int.cast_add, Int.cast_natCast, Int.cast_one] using h0 j
    have hJ0 : ∀ m : ℤ, m ≠ 0 → J m = 0 := fun m hm ↦ by
      rcases lt_or_gt_of_ne hm with hm | hm
      · rw [← hJe, ← Int.cast_neg]
        exact hpos (-m) (by omega)
      · exact hpos m hm
    obtain ⟨H, hH, hHJ, -⟩ := h.exists_conv hφ ht
    set κ := TauCeti.paleyWienerKernel Real.pi 0 with hκ
    have hG : H - J 0 • κ ∈ AnalysisToolkit.paleyWienerLp Real.pi 2 := by
      refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ PointEval.kernel_mem)
      rwa [PW, ENNReal.ofReal_ofNat] at hH
    have hv : ∀ m : ℤ, (H - J 0 • κ) ((0 + m * (Real.pi / Real.pi) : ℝ) : ℂ) = 0 := by
      intro m
      rw [div_self Real.pi_ne_zero, mul_one, zero_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hκ, PointEval.kernel_ofReal, (hHJ m).2, sub_eq_zero]
      change J m = _
      rcases eq_or_ne m 0 with rfl | hm
      · rw [Int.cast_zero, mul_zero, Real.sinc_zero, Complex.ofReal_one, mul_one]
      · rw [hJ0 m hm, Real.sinc_pi_mul_intCast hm, Complex.ofReal_zero, mul_zero]
    obtain ⟨g, -, huniq⟩ := AnalysisToolkit.existsUnique_mem_paleyWienerLp_two_lattice
      Real.pi_pos 0 (v := 0) zero_memℓp
    have hzero : H - J 0 • κ = 0 :=
      (huniq _ ⟨hG, hv⟩).trans (huniq 0 ⟨Submodule.zero_mem _, fun _ ↦ rfl⟩).symm
    refine (h.isExtremal_of_conv_eq hφ ht (c := J 0) fun y ↦ ?_).2
    change J y = _
    have e := congrFun hzero y
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero, (hHJ y).2, hκ,
      PointEval.kernel_ofReal] at e
    exact e

end HB
