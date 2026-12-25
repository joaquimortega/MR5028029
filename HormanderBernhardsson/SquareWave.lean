/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.Defs
public import HormanderBernhardsson.PointEval.ConvexAux
public import AnalysisToolkit.PaleyWiener.Spectrum
public import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# The Fourier transform of `Ψ` vanishes on `(-π, π)`

In the form that is used: `∫ f(x) sgn cos πx dx = 0` for all `f ∈ PW^1` (`integral_mul_sign_cos`,
`integral_squareFun_mul`). This is the property of `Ψ` in Section 2 of the paper.

The proof: for `f ∈ PW^1` the suprema of `|f|` over the unit intervals are summable, so that
Poisson's summation formula applies to `x ↦ f(x) e^{iπx}`. The Fourier transform of `f` vanishes
for `|ξ| ≥ 1/2`, and this gives `∑_{n ∈ ℤ} (-1)^n f(x + n) = 0`
(`hasSum_neg_one_zpow_mul`); integrate over `(-1/2, 1/2)`.

Module document: `blueprint/M08_SquareWave.md`.

## Implementation notes

The paper writes `Ψ̂ = π ĝ(ξ) ∑_n δ_{πn}` with `g = χ_{(-π,π)} Ψ` (the period of `Ψ` is `2`, so
the interval is `(-1,1)`). Here Poisson's summation formula is applied to `x ↦ f(x) e^{iπx}`, which
gives the statement for all of `PW^1` without the density of the Schwartz functions.
-/

public section

open Filter Topology PointEval MeasureTheory Set FourierTransform

namespace HB

private lemma mem_paleyWienerLp_one {f : ℂ → ℂ} (hf : f ∈ PW 1) :
    f ∈ AnalysisToolkit.paleyWienerLp Real.pi 1 := by
  rwa [PW, ENNReal.ofReal_one] at hf

/-- A function of `PW^1` is integrable on the real line. -/
theorem integrable_of_mem_PW_one {f : ℂ → ℂ} (hf : f ∈ PW 1) : Integrable fun x : ℝ ↦ f x :=
  memLp_one_iff_integrable.1 (mem_paleyWienerLp_one hf).2.2

/-- On a unit interval a function is bounded by the integral of its norm plus the norm of its
derivative. -/
private lemma norm_le_integral_norm_add_norm_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} (hg : ∀ u, HasDerivAt g (g' u) u)
    (hg' : Continuous g') {a x : ℝ} (hx : x ∈ Icc a (a + 1)) :
    ‖g x‖ ≤ ∫ u in a..(a + 1), (‖g u‖ + ‖g' u‖) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun u ↦ (hg u).continuousAt
  have ha : a ≤ a + 1 := by linarith
  have key : ∀ y ∈ Icc a (a + 1), ‖g x‖ ≤ ‖g y‖ + ∫ u in a..(a + 1), ‖g' u‖ := by
    intro y hy
    have h1 : ∫ u in y..x, g' u = g x - g y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg u)
        (hg'.intervalIntegrable _ _)
    have h2 : ‖∫ u in y..x, g' u‖ ≤ ∫ u in a..(a + 1), ‖g' u‖ := by
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
      rw [intervalIntegral.integral_of_le ha]
      exact setIntegral_mono_set hg'.norm.integrableOn_Ioc (.of_forall fun _ ↦ norm_nonneg _)
        (.of_forall fun _ hu ↦ Ioc_subset_Ioc (le_min hy.1 hx.1) (max_le hy.2 hx.2) hu)
    have h3 := norm_le_norm_add_norm_sub' (g x) (g y)
    rw [← h1] at h3
    linarith
  have hi1 : IntervalIntegrable (fun u ↦ ‖g u‖) volume a (a + 1) :=
    hgc.norm.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u ↦ ‖g' u‖) volume a (a + 1) :=
    hg'.norm.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ ↦ ‖g x‖)
    (g := fun y ↦ ‖g y‖ + ∫ u in a..(a + 1), ‖g' u‖) ha intervalIntegrable_const
    (hi1.add intervalIntegrable_const) key
  rw [intervalIntegral.integral_add hi1 intervalIntegrable_const] at h
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at h
  rwa [intervalIntegral.integral_add hi1 hi2]

/-- The bounds of `f ∈ PW^1` on the unit intervals are summable. -/
private lemma exists_summable_unit_bound {f : ℂ → ℂ} (hf : f ∈ PW 1) :
    ∃ c : ℤ → ℝ, Summable c ∧ (∀ n, 0 ≤ c n) ∧
      ∀ (n : ℤ), ∀ x ∈ Icc (n : ℝ) (n + 1), ‖f x‖ ≤ c n := by
  have hf1 := mem_paleyWienerLp_one hf
  have hd : deriv f ∈ AnalysisToolkit.paleyWienerLp Real.pi 1 :=
    AnalysisToolkit.deriv_mem_paleyWienerLp hf1
  have hdc : Continuous fun x : ℝ ↦ deriv f x :=
    hd.1.continuous.comp Complex.continuous_ofReal
  have hgi : Integrable fun x : ℝ ↦ ‖f x‖ + ‖deriv f x‖ :=
    (integrable_of_mem_PW_one hf).norm.add (memLp_one_iff_integrable.1 hd.2.2).norm
  refine ⟨fun n ↦ ∫ x in (n : ℝ)..(n + 1), (‖f x‖ + ‖deriv f x‖), ?_, fun n ↦ ?_,
    fun n x hx ↦ norm_le_integral_norm_add_norm_deriv
      (fun u ↦ (hf1.1 _).hasDerivAt.comp_ofReal) hdc hx⟩
  · simpa only [zero_add] using (hgi.hasSum_intervalIntegral 0).summable
  · exact intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ by positivity

/-- Local control of a function by its integral and that of its derivative: for `f ∈ PW^1`, the
suprema over the intervals `[n - R, n + R]`, `n ∈ ℤ`, are summable. -/
theorem exists_summable_bound {f : ℂ → ℂ} (hf : f ∈ PW 1) (R : ℝ) :
    ∃ b : ℤ → ℝ, Summable b ∧ ∀ (n : ℤ) (x : ℝ), |x| ≤ R → ‖f (x + n : ℝ)‖ ≤ b n := by
  obtain ⟨c, hc, hc0, hfc⟩ := exists_summable_unit_bound hf
  set N : ℤ := ⌈R⌉ + 1 with hN
  refine ⟨fun n ↦ ∑ j ∈ Finset.Icc (-N) N, c (n + j), ?_, fun n x hx ↦ ?_⟩
  · exact summable_sum fun j _ ↦ hc.comp_injective (add_left_injective j)
  have hx' := abs_le.1 hx
  have hR := Int.le_ceil R
  have hmem : ⌊x⌋ ∈ Finset.Icc (-N) N := by
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]
      push_cast [hN]
      linarith
    · rw [Int.floor_le_iff]
      push_cast [hN]
      linarith
  refine le_trans (hfc (n + ⌊x⌋) (x + n) ?_)
    (Finset.single_le_sum (f := fun j ↦ c (n + j)) (fun j _ ↦ hc0 _) hmem)
  have h1 := Int.floor_le x
  have h2 := (Int.lt_floor_add_one x).le
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- The Fourier integral of `f ∈ PW^1` vanishes for `|ξ| ≥ 1/2`, the end points by continuity. -/
private lemma fourier_eq_zero_of_half_le {f : ℂ → ℂ} (hf : f ∈ PW 1) {ξ : ℝ}
    (hξ : 1 / 2 ≤ |ξ|) : 𝓕 (fun x : ℝ ↦ f x) ξ = 0 := by
  have hc : Continuous (𝓕 fun x : ℝ ↦ f x) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
      (integrable_of_mem_PW_one hf)
  have h0 : ∀ η : ℝ, 1 / 2 < |η| → 𝓕 (fun x : ℝ ↦ f x) η = 0 := fun η hη ↦ by
    refine AnalysisToolkit.fourier_eq_zero_of_mem_paleyWienerLp_one (mem_paleyWienerLp_one hf) ?_
    nlinarith [Real.pi_pos]
  set g : ℝ → ℂ := fun a ↦ 𝓕 (fun x : ℝ ↦ f x) (a * ξ) with hg
  have h1 : Tendsto g (𝓝[>] 1) (𝓝 (g 1)) :=
    ((hc.comp (continuous_id.mul continuous_const)).tendsto 1).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 1 < a)
    refine (h0 _ ?_).symm
    rw [abs_mul, abs_of_pos (zero_lt_one.trans ha)]
    nlinarith
  have h := tendsto_nhds_unique h1 h2
  simpa only [hg, one_mul] using h

/-- `∑_{n ∈ ℤ} (-1)^n f(x + n) = 0` for `f ∈ PW^1`. -/
theorem hasSum_neg_one_zpow_mul {f : ℂ → ℂ} (hf : f ∈ PW 1) (x : ℝ) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * f (x + n : ℝ)) 0 := by
  set e : ℝ → ℂ := fun y ↦ Complex.exp (Real.pi * y * Complex.I) with he
  have hec : Continuous e := by fun_prop
  have hen : ∀ y : ℝ, ‖e y‖ = 1 := fun y ↦ by
    simp only [he, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  set h : C(ℝ, ℂ) := ⟨fun y ↦ f y * e y, (continuous_ofReal_comp hf).mul hec⟩ with hh
  have hF : ∀ ξ : ℝ, 𝓕 (h : ℝ → ℂ) ξ = 𝓕 (fun y : ℝ ↦ f y) (ξ - 1 / 2) := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [hh, he, ContinuousMap.coe_mk, smul_eq_mul]
    rw [mul_left_comm, ← Complex.exp_add, mul_comm]
    congr 2
    push_cast
    ring
  have hF0 : ∀ m : ℤ, 𝓕 (h : ℝ → ℂ) m = 0 := fun m ↦ by
    rw [hF]
    refine fourier_eq_zero_of_half_le hf ?_
    rcases le_or_gt m 0 with hm | hm
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hnorm : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ ↦ ‖(h.comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ := fun K ↦ by
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
    obtain ⟨b, hb, hfb⟩ := exists_summable_bound hf (max R 0)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hb
    have hb0 : 0 ≤ b n :=
      (norm_nonneg _).trans (hfb n 0 (by rw [abs_zero]; exact le_max_right _ _))
    refine (ContinuousMap.norm_le _ hb0).2 fun y ↦ ?_
    have hy : |(y : ℝ)| ≤ max R 0 := by
      have := hR y.property
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    calc ‖(h.comp (ContinuousMap.addRight (n : ℝ))).restrict K y‖
        = ‖f ((y : ℝ) + n : ℝ) * e ((y : ℝ) + n)‖ := rfl
      _ ≤ b n := by
          rw [norm_mul, hen, mul_one]
          exact hfb n y hy
  have hP := Real.tsum_eq_tsum_fourier hnorm (by simp only [hF0, summable_zero]) x
  simp only [hF0, zero_mul, tsum_zero] at hP
  have hsum : Summable fun n : ℤ ↦ h (x + n) := by
    obtain ⟨b, hb, hfb⟩ := exists_summable_bound hf |x|
    refine Summable.of_norm_bounded hb fun n ↦ ?_
    simp only [hh, ContinuousMap.coe_mk, norm_mul, hen, mul_one]
    exact hfb n x le_rfl
  have hH := hsum.hasSum
  rw [hP] at hH
  have hsplit : ∀ n : ℤ, h (x + n) = e x * ((-1) ^ n * f (x + n : ℝ)) := fun n ↦ by
    have : e (x + n) = e x * (-1) ^ n := by
      simp only [he]
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hh, ContinuousMap.coe_mk, this]
    ring
  simp only [hsplit] at hH
  have h' := hH.mul_left (e x)⁻¹
  have hex : e x ≠ 0 := Complex.exp_ne_zero _
  simpa only [inv_mul_cancel_left₀ hex, mul_zero] using h'

/-- `sgn cos π(x + n) = (-1)^n` for `-1/2 < x < 1/2`. -/
private lemma sign_cos_add_int {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (n : ℤ) :
    ((SignType.sign (Real.cos (Real.pi * (x + n))) : ℝ) : ℂ) = (-1) ^ n := by
  have hpos : 0 < Real.cos (Real.pi * x) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos, hx.1]
    · nlinarith [Real.pi_pos, hx.2]
  rw [mul_add, mul_comm Real.pi (n : ℝ), Real.cos_add_int_mul_pi]
  rcases Int.even_or_odd n with hn | hn
  · rw [hn.neg_one_zpow, hn.neg_one_zpow, one_mul, sign_pos hpos]
    simp
  · rw [hn.neg_one_zpow, hn.neg_one_zpow, neg_one_mul, sign_neg (neg_neg_of_pos hpos)]
    simp

private lemma measurable_sign_cos :
    Measurable fun x : ℝ ↦ ((SignType.sign (Real.cos (Real.pi * x)) : ℝ) : ℂ) := by
  have h : ∀ y : ℝ, ((SignType.sign y : ℝ) : ℂ) =
      if 0 < y then 1 else if y < 0 then -1 else 0 := fun y ↦ by
    rw [sign_apply]
    split_ifs <;> simp
  have hm : Measurable fun x : ℝ ↦ Real.cos (Real.pi * x) := by fun_prop
  simp only [h]
  exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const
    (Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const)

private lemma norm_sign_le (y : ℝ) : ‖((SignType.sign y : ℝ) : ℂ)‖ ≤ 1 := by
  rcases SignType.sign y with _ | _ | _ <;> simp

private lemma integrable_mul_sign_cos {f : ℂ → ℂ} (hf : f ∈ PW 1) :
    Integrable fun x : ℝ ↦ f x * ((SignType.sign (Real.cos (Real.pi * x)) : ℝ) : ℂ) :=
  (integrable_of_mem_PW_one hf).mul_bdd (c := 1) measurable_sign_cos.aestronglyMeasurable
    (.of_forall fun _ ↦ norm_sign_le _)

/-- `∫ f(x) sgn cos πx dx = 0` for `f ∈ PW^1`. -/
theorem integral_mul_sign_cos {f : ℂ → ℂ} (hf : f ∈ PW 1) :
    ∫ x : ℝ, f x * ((SignType.sign (Real.cos (Real.pi * x)) : ℝ) : ℂ) = 0 := by
  have h1 := (integrable_mul_sign_cos hf).hasSum_intervalIntegral (-(1 / 2))
  have hfc := continuous_ofReal_comp hf
  obtain ⟨b, hb, hfb⟩ := exists_summable_bound hf 1
  have h2 : HasSum (fun n : ℤ ↦ ∫ x in (-(1 / 2) : ℝ)..(1 / 2), (-1 : ℂ) ^ n * f (x + n : ℝ))
      (∫ _ in (-(1 / 2) : ℝ)..(1 / 2), (0 : ℂ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ b n)
      (fun n ↦ ?_) (fun n ↦ .of_forall fun x hx ↦ ?_) (.of_forall fun _ _ ↦ hb)
      intervalIntegrable_const (.of_forall fun x _ ↦ hasSum_neg_one_zpow_mul hf x)
    · exact (continuous_const.mul (hfc.comp
        (continuous_id.add continuous_const))).aestronglyMeasurable
    · rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      refine hfb n x ?_
      rw [uIoc_of_le (by norm_num)] at hx
      exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [intervalIntegral.integral_zero] at h2
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  have e := intervalIntegral.integral_comp_add_right (a := (-(1 / 2) : ℝ)) (b := 1 / 2)
    (fun x : ℝ ↦ f x * ((SignType.sign (Real.cos (Real.pi * x)) : ℝ) : ℂ)) (n : ℝ)
  rw [show (-(1 / 2) : ℝ) + n + 1 = 1 / 2 + n by ring, ← e]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ, x ≠ 1 / 2 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton, Real.volume_singleton]
  filter_upwards [hne] with x hx hmem
  rw [uIoc_of_le (by norm_num)] at hmem
  rw [sign_cos_add_int ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩, mul_comm]

/-- The Fourier transform of `Ψ` vanishes on `(-π, π)`: `Ψ` is orthogonal to `PW^1`. -/
theorem integral_squareFun_mul (φ : ℂ → ℂ) {f : ℂ → ℂ} (hf : f ∈ PW 1) :
    Integrable (fun x : ℝ ↦ squareFun φ x * f x) ∧ ∫ x : ℝ, squareFun φ x * f x = 0 := by
  have e : (fun x : ℝ ↦ squareFun φ x * f x) = fun x : ℝ ↦ (-((normPow 1 φ : ℂ))⁻¹) *
      (f x * ((SignType.sign (Real.cos (Real.pi * x)) : ℝ) : ℂ)) := by
    funext x
    simp only [squareFun]
    push_cast
    ring
  rw [e]
  refine ⟨(integrable_mul_sign_cos hf).const_mul _, ?_⟩
  rw [integral_const_mul, integral_mul_sign_cos hf, mul_zero]

end HB
