/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.PointEval.Basic
public import TauCeti.Analysis.Complex.DivisorFactorization
public import TauCeti.Analysis.Complex.Hadamard.OrderOne
public import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability

/-!
# Entire functions of exponential type with real zeros

The consequences of Hadamard's factorization theorem that the paper uses.

This file is part of the formalization of O. F. Brevig, A. Chirre, J. Ortega-Cerdà, K. Seip, *Point
evaluation in Paley–Wiener spaces*, J. Anal. Math. 153 (2024), 595–670
(<https://github.com/joaquimortega/MR4802989>), reduced to what is used here. The numbers are those
of that paper.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p t : ℝ} {f g : ℂ → ℂ}

/-! ### Hadamard's factorization in the form used here -/

/-- A function of exponential type has order at most one. -/
theorem orderLE_one_of_isExpTypeLE (ht : AnalysisToolkit.IsExpTypeLE t f) :
    TauCeti.OrderLE f 1 := by
  refine TauCeti.orderLE_of_forall_exists_norm_le_mul_exp_rpow fun b hb ↦ ?_
  obtain ⟨C, hC0, hC⟩ := ht.exists_pos one_pos
  set a := max (t + 1) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  refine ⟨C * Real.exp (a * a ^ (b - 1)⁻¹), fun z ↦ (hC z).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have hr0 := norm_nonneg z
  have hb1 : 0 < b - 1 := by linarith
  have h1 : (t + 1) * ‖z‖ ≤ a * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hr0
  refine h1.trans ?_
  rcases le_or_gt a (‖z‖ ^ (b - 1)) with h | h
  · have h2 : ‖z‖ ^ (b - 1) * ‖z‖ = ‖z‖ ^ b := by
      conv_rhs => rw [show b = b - 1 + 1 by ring]
      rw [Real.rpow_add' hr0 (by linarith), Real.rpow_one]
    have h3 : 0 ≤ a * a ^ (b - 1)⁻¹ := mul_nonneg ha0 (Real.rpow_nonneg ha0 _)
    calc a * ‖z‖ ≤ ‖z‖ ^ (b - 1) * ‖z‖ := mul_le_mul_of_nonneg_right h hr0
      _ ≤ _ := by linarith
  · have h2 : ‖z‖ ≤ a ^ (b - 1)⁻¹ := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hr0 _) h.le (inv_nonneg.2 hb1.le)
      rwa [Real.rpow_rpow_inv hr0 hb1.ne'] at this
    calc a * ‖z‖ ≤ a * a ^ (b - 1)⁻¹ := mul_le_mul_of_nonneg_left h2 ha0
      _ ≤ a * a ^ (b - 1)⁻¹ + ‖z‖ ^ b := le_add_of_nonneg_right (Real.rpow_nonneg hr0 _)

/-- Hadamard's factorization `f(z) = f(0) e^{bz} P(z)`, where `b = f'(0)/f(0)` and `P` is the
canonical product of genus one over the zeros of `f`. -/
theorem hadamard_eq (hf : Differentiable ℂ f) (ht : AnalysisToolkit.IsExpTypeLE t f)
    (h0 : f 0 ≠ 0) (z : ℂ) :
    f z = f 0 * Complex.exp (logDeriv f 0 * z) * TauCeti.divisorProductOne f z :=
  (orderLE_one_of_isExpTypeLE ht).eq_mul_cexp_logDeriv_mul_divisorProductOne hf h0 z

/-- The canonical product of genus one converges unconditionally, each zero `ρ` repeated according
to its multiplicity. -/
theorem hadamard_hasProd (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE t f) (z : ℂ) :
    HasProd (fun ρ : ℂ ↦ ((1 - ρ⁻¹ * z) * Complex.exp (ρ⁻¹ * z)) ^ analyticOrderNatAt f ρ)
      (TauCeti.divisorProductOne f z) := by
  have h := TauCeti.hasProd_divisorProductOne
    ((orderLE_one_of_isExpTypeLE ht).summable_divisor_toNat_mul_norm_inv_sq hf (by norm_num)) z
  simpa only [hf.divisor_univ_eq_analyticOrderNatAt, Int.toNat_natCast,
    Complex.weierstrassFactor_one_left] using h

/-- A nonzero entire function has finitely many zeros in a bounded set of real numbers. -/
theorem finite_realZeros_inter_Icc (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (a b : ℝ) :
    (realZeros f ∩ Icc a b).Finite := by
  by_contra h
  obtain ⟨x, -, hx⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_Icc inter_subset_right
  have h1 : ∃ᶠ y : ℝ in 𝓝[≠] x, f y = 0 :=
    (accPt_iff_frequently_nhdsNE.1 hx).mono fun y hy ↦ hy.1
  have h2 : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousWithinAt,
      eventually_nhdsWithin_of_forall fun y hy ↦ by simpa using hy⟩
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  exact h0 (hfa.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ (x : ℂ)) (h2.frequently h1) (mem_univ 0))

/-- Real on `ℝ`: `f(conj z) = conj f(z)`. -/
theorem conj_apply_conj_of_real (hf : Differentiable ℂ f) (hr : ∀ x : ℝ, (f x).im = 0) (z : ℂ) :
    starRingEnd ℂ (f (starRingEnd ℂ z)) = f z := by
  have hg : Differentiable ℂ fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w)) := fun w ↦ by
    have := (hf (starRingEnd ℂ w)).conj_conj
    simpa [Function.comp_def] using this
  have h2 : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousWithinAt,
      eventually_nhdsWithin_of_forall fun y hy ↦ by simpa using hy⟩
  have h3 : ∃ᶠ w in 𝓝[≠] (0 : ℂ), starRingEnd ℂ (f (starRingEnd ℂ w)) = f w :=
    h2.frequently (Frequently.of_forall fun x : ℝ ↦ by
      rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.2 (hr x)])
  have h4 := AnalyticOnNhd.eq_of_frequently_eq (𝕜 := ℂ)
    (fun w _ ↦ hg.analyticAt w) (fun w _ ↦ hf.analyticAt w) h3
  exact congrFun h4 z

/-- Two functions of exponential type with the same zeros, with multiplicities, differ by a factor
`c e^{az}`. -/
theorem exists_eq_mul_exp_mul (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (htf : AnalysisToolkit.IsExpTypeLE t f) (htg : AnalysisToolkit.IsExpTypeLE t g)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) (h : ∀ z, analyticOrderAt f z = analyticOrderAt g z) :
    ∃ a : ℂ, ∀ z, g z = g 0 / f 0 * Complex.exp (a * z) * f z := by
  have hP : TauCeti.divisorProductOne g = TauCeti.divisorProductOne f := by
    funext z
    refine (hadamard_hasProd hg htg z).unique ?_
    have hord (ρ : ℂ) : analyticOrderNatAt g ρ = analyticOrderNatAt f ρ := by
      rw [analyticOrderNatAt, analyticOrderNatAt, h ρ]
    simpa only [hord] using hadamard_hasProd hf htf z
  refine ⟨logDeriv g 0 - logDeriv f 0, fun z ↦ ?_⟩
  rw [hadamard_eq hg htg hg0 z, hP, sub_mul, Complex.exp_sub]
  conv_rhs => rw [hadamard_eq hf htf hf0 z]
  have := Complex.exp_ne_zero (logDeriv f 0 * z)
  field_simp

/-- The product representation of an even function of exponential type whose zeros are the simple
zeros `±t_n`. -/
theorem hasProd_one_sub_sq_div_sq (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE t f) (h0 : f 0 = 1) (he : ∀ z, f (-z) = f z)
    {s : ℕ → ℝ} (hs : StrictMono s) (hs0 : 0 < s 0)
    (hz : ∀ z : ℂ, f z = 0 ↔ ∃ n, z = s n ∨ z = -s n) (h1 : ∀ n, deriv f (s n) ≠ 0) (z : ℂ) :
    HasProd (fun n ↦ 1 - z ^ 2 / (s n : ℂ) ^ 2) (f z) := by
  have h00 : f 0 ≠ 0 := by simp [h0]
  have hfa (w : ℂ) : AnalyticAt ℂ f w := hf.analyticAt w
  have hd0 : deriv f 0 = 0 := by
    have h1 : deriv (fun w ↦ f (-w)) 0 = -deriv f (-0) := deriv_comp_neg f 0
    rw [funext he, neg_zero] at h1
    exact CharZero.eq_neg_self_iff.1 h1
  have hP : TauCeti.divisorProductOne f z = f z := by
    rw [hadamard_eq hf ht h00 z, logDeriv_apply, hd0, h0]
    simp
  have hsn (n : ℕ) : 0 < s n := hs0.trans_le (hs.monotone n.zero_le)
  set e : ℕ × Bool → ℂ := fun q ↦ bif q.2 then (s q.1 : ℂ) else -(s q.1 : ℂ) with he_def
  have he_inj : Function.Injective e := by
    rintro ⟨n, b⟩ ⟨m, c⟩ h
    have h' := congrArg Complex.re h
    have hn := hsn n
    have hm := hsn m
    cases b <;> cases c <;>
      simp only [he_def, Bool.cond_true, Bool.cond_false, Complex.neg_re, Complex.ofReal_re] at h'
    · rw [hs.injective (neg_injective h')]
    · linarith
    · linarith
    · rw [hs.injective h']
  have hsimple (q : ℕ × Bool) : analyticOrderNatAt f (e q) = 1 := by
    obtain ⟨n, b⟩ := q
    have hz0 : f (e (n, b)) = 0 := by
      rw [hz]
      exact ⟨n, by cases b <;> simp [he_def]⟩
    have hd : deriv f (e (n, b)) ≠ 0 := by
      cases b
      · have h1' : deriv (fun w ↦ f (-w)) (s n : ℂ) = -deriv f (-(s n : ℂ)) := deriv_comp_neg f _
        rw [funext he] at h1'
        simp only [he_def, Bool.cond_false]
        intro h
        exact h1 n (by rw [h1', h, neg_zero])
      · exact h1 n
    have := (hfa (e (n, b))).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
    simp only [hz0, sub_zero] at this
    rw [analyticOrderNatAt, this]
    rfl
  have hsupp : ∀ ρ ∉ Set.range e,
      ((1 - ρ⁻¹ * z) * Complex.exp (ρ⁻¹ * z)) ^ analyticOrderNatAt f ρ = 1 := by
    intro ρ hρ
    by_cases hm : analyticOrderNatAt f ρ = 0
    · rw [hm, pow_zero]
    obtain ⟨n, hn | hn⟩ := (hz ρ).1 (apply_eq_zero_of_analyticOrderNatAt_ne_zero hm)
    · exact absurd ⟨(n, true), hn.symm⟩ hρ
    · exact absurd ⟨(n, false), hn.symm⟩ hρ
  have h2 := (he_inj.hasProd_iff hsupp).2 (hadamard_hasProd hf ht z)
  rw [hP] at h2
  refine h2.prod_fiberwise fun n ↦ ?_
  have h3 := hasProd_fintype fun b : Bool ↦
    ((1 - (e (n, b))⁻¹ * z) * Complex.exp ((e (n, b))⁻¹ * z)) ^ analyticOrderNatAt f (e (n, b))
  have h4 : 1 - z ^ 2 / (s n : ℂ) ^ 2 = ∏ b : Bool,
      ((1 - (e (n, b))⁻¹ * z) * Complex.exp ((e (n, b))⁻¹ * z)) ^
        analyticOrderNatAt f (e (n, b)) := by
    simp only [Fintype.prod_bool, hsimple, pow_one]
    simp only [he_def, Bool.cond_true, Bool.cond_false, inv_neg, neg_mul, sub_neg_eq_add]
    rw [mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    ring
  rw [h4]
  exact h3

/-! ### Countability of the real zeros, and the sequence of positive zeros -/

variable {s : ℕ → ℝ}

/-- The terms of the sequence of positive zeros are positive. -/
lemma IsZeroSeq.pos (ht : IsZeroSeq f s) (n : ℕ) : 0 < s n :=
  ht.2.1.trans_le (ht.1.monotone (Nat.zero_le n))

/-- The terms of the sequence of positive zeros are zeros. -/
lemma IsZeroSeq.apply_eq_zero (ht : IsZeroSeq f s) (n : ℕ) : f (s n) = 0 :=
  (ht.2.2.2 _).2 ⟨n, Or.inl rfl⟩

end PointEval
