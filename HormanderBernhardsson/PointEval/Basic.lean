/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.PointEval.Defs
public import AnalysisToolkit.PaleyWiener.Lattice
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The constant `C_p` and the extremal problem

Basic facts on `C_p`: (1.1), (1.6), the power trick (Lemma 2.1), existence of extremal functions,
the type of an extremal function is exactly `π`, extremal functions are real on `ℝ` (Lemma 2.3),
the reproducing formula (1.2), and `C_2 = 1`.

This file is part of the formalization of O. F. Brevig, A. Chirre, J. Ortega-Cerdà, K. Seip, *Point
evaluation in Paley–Wiener spaces*, J. Anal. Math. 153 (2024), 595–670
(<https://github.com/joaquimortega/MR4802989>), reduced to what is used here. The numbers are those
of that paper.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace PointEval

variable {p q : ℝ} {f φ : ℂ → ℂ}

/-- `|f|^p` is continuous on `ℝ` for `f ∈ PW^p`. -/
lemma continuous_norm_rpow (hp : 0 < p) (hf : f ∈ PW p) :
    Continuous fun x : ℝ ↦ ‖f x‖ ^ p :=
  (hf.1.continuous.comp Complex.continuous_ofReal).norm.rpow_const
    fun _ ↦ Or.inr hp.le

/-- `‖f‖_p^p` is nonnegative. -/
lemma normPow_nonneg (p : ℝ) (f : ℂ → ℂ) : 0 ≤ normPow p f :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- The reproducing kernel of `PW^2` at the origin is `sinc πx` on the real line. -/
lemma kernel_ofReal (x : ℝ) :
    TauCeti.paleyWienerKernel Real.pi 0 x = (Real.sinc (Real.pi * x) : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h := TauCeti.paleyWienerKernel_ofReal_self Real.pi 0
    rw [Complex.ofReal_zero] at h
    rw [Complex.ofReal_zero, h, mul_zero, Real.sinc_zero, Complex.ofReal_one]
    exact div_self (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  · have h : (x : ℂ) ≠ conj (0 : ℂ) := by simpa using hx
    rw [TauCeti.paleyWienerKernel_eq _ h, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)]
    simp

/-- The reproducing kernel at the origin belongs to `PW^2`. -/
lemma kernel_mem :
    TauCeti.paleyWienerKernel Real.pi 0 ∈ AnalysisToolkit.paleyWienerLp Real.pi 2 := by
  refine (AnalysisToolkit.mem_paleyWienerLp_two_iff Real.pi_pos.le).2
    ⟨_, TauCeti.memLp_paleyWienerKernel_density Real.pi 0, ?_⟩
  funext z
  exact (TauCeti.paleyWienerKernel_def _ _ _).symm

/-- `PW^p` is stable under `z ↦ -z`. -/
lemma comp_neg_mem_PW (hf : f ∈ PW p) : (fun z ↦ f (-z)) ∈ PW p := by
  have h := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hf (a := -1) (by norm_num)
  rw [abs_neg, abs_one, one_mul] at h
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h
  exact h

/-- The power trick: if `f ∈ PW^r` then `z ↦ f (z / k) ^ k` is in `PW^{r/k}`. -/
private lemma comp_div_pow_mem {k : ℕ} (hk : 0 < k) {r : ℝ≥0∞}
    (hf : f ∈ AnalysisToolkit.paleyWienerLp Real.pi r) :
    (fun z ↦ f (((k : ℝ)⁻¹ : ℝ) * z) ^ k) ∈
      AnalysisToolkit.paleyWienerLp Real.pi (r / k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hg := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hf (a := (k : ℝ)⁻¹)
    (inv_ne_zero hk'.ne')
  refine ⟨hg.1.pow k, ?_, ?_⟩
  · have h := hg.2.1.pow k
    rwa [abs_of_pos (inv_pos.2 hk'), mul_inv_cancel_left₀ hk'.ne'] at h
  · have h := hg.2.2.norm_rpow_div (q := (k : ℝ≥0∞)) (Or.inr (Nat.cast_ne_zero.2 hk.ne'))
      (ENNReal.natCast_ne_top k)
    rw [ENNReal.toReal_natCast] at h
    refine (memLp_norm_iff ?_).1 (by simpa only [Real.rpow_natCast, norm_pow] using h)
    exact ((hg.1.pow k).continuous.comp Complex.continuous_ofReal).aestronglyMeasurable

/-- The functions of `PW^p` have integrable `|f|^p` on `ℝ`. -/
theorem integrable_norm_rpow_of_mem_PW (hp : 0 < p) (hf : f ∈ PW p) :
    Integrable fun x : ℝ ↦ ‖f x‖ ^ p := by
  have h := hf.2.2.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hp.le] using h

/-- Some constant satisfies (1.1) at the origin (Plancherel–Pólya). -/
private lemma exists_const (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ PW p, ‖f 0‖ ^ p ≤ C * normPow p f := by
  refine ⟨2 * Real.exp (p * |Real.pi| * 1) / (Real.pi * 1), by positivity, fun f hf ↦ ?_⟩
  have h := hf.2.1.enorm_rpow_le_lintegral hf.1 hp one_pos 0
  have hint : ∫⁻ x : ℝ, ‖f x‖ₑ ^ p = ENNReal.ofReal (normPow p f) := by
    rw [normPow, ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_of_mem_PW hp hf)
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hint, Complex.zero_im, abs_zero, mul_zero, Real.exp_zero, mul_one,
    ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (normPow_nonneg p f))).1 h

/-- The infimum defining `C_p` is attained. -/
private lemma pointConst_mem (hp : 0 < p) :
    pointConst p ∈ {C : ℝ | 0 ≤ C ∧ ∀ f ∈ PW p, ‖f 0‖ ^ p ≤ C * normPow p f} := by
  refine IsClosed.csInf_mem ?_ (exists_const hp) ⟨0, fun C hC ↦ hC.1⟩
  rw [ofPred_and]
  refine (isClosed_le continuous_const continuous_id).inter ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_id.mul continuous_const)

/-- `C_p` is nonnegative. -/
private lemma pointConst_nonneg (hp : 0 < p) : 0 ≤ pointConst p := (pointConst_mem hp).1

/-- (1.1) at the origin, with the constant `C_p`. -/
theorem norm_rpow_le_pointConst_mul (hp : 0 < p) (hf : f ∈ PW p) :
    ‖f 0‖ ^ p ≤ pointConst p * normPow p f :=
  (pointConst_mem hp).2 f hf

/-- (1.1) at every real point. -/
theorem norm_rpow_ofReal_le_pointConst_mul (hp : 0 < p) (hf : f ∈ PW p) (x : ℝ) :
    ‖f x‖ ^ p ≤ pointConst p * normPow p f := by
  have h := norm_rpow_le_pointConst_mul hp
    (AnalysisToolkit.comp_add_ofReal_mem_paleyWienerLp hf x : (fun z ↦ f (z + x)) ∈ PW p)
  have e : normPow p (fun z ↦ f (z + x)) = normPow p f := by
    simp only [normPow, ← Complex.ofReal_add]
    exact integral_add_right_eq_self (fun y : ℝ ↦ ‖f y‖ ^ p) x
  rwa [e, zero_add] at h

/-- `C_p` is the smallest constant in (1.1). -/
theorem pointConst_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ f ∈ PW p, ‖f 0‖ ^ p ≤ C * normPow p f) :
    pointConst p ≤ C :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC, h⟩

/-- `C_p` is positive. -/
theorem pointConst_pos (hp : 0 < p) : 0 < pointConst p := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / p)
  have hk' : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := Nat.cast_pos.1 hk'
  have hle : (2 : ℝ≥0∞) / k ≤ ENNReal.ofReal p := by
    have e : (2 : ℝ≥0∞) / k = ENNReal.ofReal (2 / k) := by
      rw [ENNReal.ofReal_div_of_pos hk', ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [e]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hk']
    rw [div_lt_iff₀ hp] at hk
    linarith
  have hs := AnalysisToolkit.paleyWienerLp_mono_exponent hle (comp_div_pow_mem hk0 kernel_mem)
  have h := norm_rpow_le_pointConst_mul hp hs
  have h0 : TauCeti.paleyWienerKernel Real.pi 0 0 = 1 := by
    simpa using kernel_ofReal 0
  rw [mul_zero, h0, one_pow, norm_one, Real.one_rpow] at h
  refine (pointConst_nonneg hp).lt_of_ne fun h' ↦ ?_
  rw [← h', zero_mul] at h
  exact absurd h (by norm_num)

/-- The integral of `|f|^p` is positive if `f ∈ PW^p` is not zero at the origin. -/
theorem normPow_pos (hp : 0 < p) (hf : f ∈ PW p) (h0 : f 0 ≠ 0) : 0 < normPow p f := by
  have h := norm_rpow_le_pointConst_mul hp hf
  have h1 : 0 < ‖f 0‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _
  exact pos_of_mul_pos_right (h1.trans_le h) (pointConst_nonneg hp)

/-- The extremal problem (1.6) has a solution, for every `0 < p < ∞`. -/
theorem exists_isExtremal (hp : 0 < p) : ∃ φ, IsExtremal p φ := by
  set S : Set ℝ := normPow p '' {f | f ∈ PW p ∧ f 0 = 1}
  have hne : S.Nonempty := by
    obtain ⟨f, hf, h0⟩ : ∃ f ∈ PW p, f 0 ≠ 0 := by
      by_contra! h
      refine (pointConst_pos hp).not_ge (pointConst_le le_rfl fun f hf ↦ ?_)
      rw [h f hf, norm_zero, Real.zero_rpow hp.ne', zero_mul]
    exact ⟨_, (f 0)⁻¹ • f, ⟨Submodule.smul_mem _ _ hf, by simp [h0]⟩, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, _, rfl⟩
    exact normPow_nonneg p f
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf hne hbdd
  choose F hF hFu using huS
  obtain ⟨B, hB⟩ := hu.bddAbove_range
  set M : ℝ := (pointConst p * B) ^ p⁻¹
  have hreal : ∀ n (x : ℝ), ‖F n x‖ ≤ M := by
    intro n x
    have h1 : ‖F n x‖ ^ p ≤ pointConst p * B := by
      refine (norm_rpow_ofReal_le_pointConst_mul hp (hF n).1 x).trans ?_
      rw [hFu n]
      exact mul_le_mul_of_nonneg_left (hB (mem_range_self n)) (pointConst_nonneg hp)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 hp.le)
    rwa [Real.rpow_rpow_inv (norm_nonneg _) hp.ne'] at h2
  have hM : 0 ≤ M := (norm_nonneg _).trans (hreal 0 0)
  have hgrow : ∀ n z, ‖F n z‖ ≤ M * Real.exp (Real.pi * |z.im|) := fun n z ↦
    (hF n).1.2.1.norm_le_mul_exp_abs_im (hF n).1.1 (hreal n) z
  have hloc : TauCeti.IsLocallyBoundedOn F univ := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine ⟨M * Real.exp (Real.pi * R), fun n z hz ↦ (hgrow n z).trans ?_⟩
    gcongr
    exact (Complex.abs_im_le_norm z).trans (hR z hz)
  obtain ⟨σ, g, hσ, hg, hlim⟩ :=
    TauCeti.montel isOpen_univ (fun n ↦ (hF n).1.1.differentiableOn) hloc
  have hpt : ∀ z, Tendsto (fun n ↦ F (σ n) z) atTop (𝓝 (g z)) := fun z ↦
    hlim.tendsto_at (mem_univ z)
  have hgd : Differentiable ℂ g := differentiableOn_univ.1 hg
  have hg0 : g 0 = 1 := by
    refine tendsto_nhds_unique (hpt 0) ?_
    simp only [(hF _).2, tendsto_const_nhds_iff]
  have hggrow : ∀ z, ‖g z‖ ≤ M * Real.exp (Real.pi * |z.im|) := fun z ↦
    le_of_tendsto' (hpt z).norm fun n ↦ hgrow _ z
  have hgc : Continuous fun x : ℝ ↦ ‖g x‖ ^ p :=
    (hgd.continuous.comp Complex.continuous_ofReal).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hfatou : ∫⁻ x : ℝ, ENNReal.ofReal (‖g x‖ ^ p) ≤ ENNReal.ofReal (sInf S) := by
    have h1 : ∀ x : ℝ, Tendsto (fun n ↦ ENNReal.ofReal (‖F (σ n) x‖ ^ p)) atTop
        (𝓝 (ENNReal.ofReal (‖g x‖ ^ p))) := fun x ↦
      ENNReal.tendsto_ofReal ((hpt x).norm.rpow_const (Or.inr hp.le))
    have h2 : ∀ n, ∫⁻ x : ℝ, ENNReal.ofReal (‖F (σ n) x‖ ^ p) = ENNReal.ofReal (u (σ n)) := by
      intro n
      rw [← hFu (σ n), normPow, ofReal_integral_eq_lintegral_ofReal
        (integrable_norm_rpow_of_mem_PW hp (hF _).1)
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    calc ∫⁻ x : ℝ, ENNReal.ofReal (‖g x‖ ^ p)
        = ∫⁻ x : ℝ, liminf (fun n ↦ ENNReal.ofReal (‖F (σ n) x‖ ^ p)) atTop :=
          lintegral_congr fun x ↦ (h1 x).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x : ℝ, ENNReal.ofReal (‖F (σ n) x‖ ^ p)) atTop :=
          lintegral_liminf_le fun n ↦
            (continuous_norm_rpow hp (hF _).1).measurable.ennreal_ofReal
      _ = ENNReal.ofReal (sInf S) := by
          simp only [h2]
          exact (ENNReal.tendsto_ofReal (hu.comp hσ.tendsto_atTop)).liminf_eq
  have hgint : Integrable fun x : ℝ ↦ ‖g x‖ ^ p :=
    ⟨hgc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).2
        (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  have hgmem : g ∈ PW p := by
    refine AnalysisToolkit.mem_paleyWienerLp_of_norm_le_im Real.pi_pos.le hgd hggrow ?_
    refine (integrable_norm_rpow_iff ?_ (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top).1 ?_
    · exact (hgd.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
    · simpa only [ENNReal.toReal_ofReal hp.le] using hgint
  have hgle : normPow p g ≤ sInf S := by
    have h0 : 0 ≤ sInf S := by
      refine le_csInf hne ?_
      rintro _ ⟨f, _, rfl⟩
      exact normPow_nonneg p f
    rw [← ENNReal.ofReal_le_ofReal_iff h0, normPow, ofReal_integral_eq_lintegral_ofReal hgint
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact hfatou
  exact ⟨g, hgmem, hg0, fun f hf h0 ↦ hgle.trans (csInf_le hbdd ⟨f, ⟨hf, h0⟩, rfl⟩)⟩

/-- (1.6): `1 / C_p` is the value of the extremal problem. -/
theorem IsExtremal.pointConst_eq (hp : 0 < p) (hφ : IsExtremal p φ) :
    pointConst p = (normPow p φ)⁻¹ := by
  have hpos : 0 < normPow p φ := normPow_pos hp hφ.1 (by simp [hφ.2.1])
  refine le_antisymm (pointConst_le (inv_nonneg.2 hpos.le) fun f hf ↦ ?_) ?_
  · rcases eq_or_ne (f 0) 0 with h0 | h0
    · rw [h0, norm_zero, Real.zero_rpow hp.ne']
      exact mul_nonneg (inv_nonneg.2 hpos.le) (normPow_nonneg p f)
    have h := hφ.2.2 ((f 0)⁻¹ • f) (Submodule.smul_mem _ _ hf) (by simp [h0])
    have e : normPow p ((f 0)⁻¹ • f) = (‖f 0‖ ^ p)⁻¹ * normPow p f := by
      simp only [normPow, Pi.smul_apply, norm_smul, norm_inv]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only
      rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow (norm_nonneg _)]
    have h1 : 0 < ‖f 0‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _
    rw [e, le_inv_mul_iff₀ h1] at h
    rwa [le_inv_mul_iff₀ hpos, mul_comm]
  · have h := norm_rpow_le_pointConst_mul hp hφ.1
    rw [hφ.2.1, norm_one, Real.one_rpow] at h
    rwa [inv_le_iff_one_le_mul₀ hpos]

/-- (1.6): a function of `PW^p` with value `1` at the origin and norm at most `1 / C_p` is a
solution. -/
theorem isExtremal_of_normPow_le (hp : 0 < p) (hφ : φ ∈ PW p) (h0 : φ 0 = 1)
    (h : normPow p φ ≤ (pointConst p)⁻¹) : IsExtremal p φ := by
  refine ⟨hφ, h0, fun f hf hf0 ↦ h.trans ?_⟩
  have h1 := norm_rpow_le_pointConst_mul hp hf
  rw [hf0, norm_one, Real.one_rpow] at h1
  rwa [inv_le_iff_one_le_mul₀' (pointConst_pos hp)]

/-- An extremal function has exponential type exactly `π`. -/
theorem IsExtremal.not_isExpTypeLE (hp : 0 < p) (hφ : IsExtremal p φ) {τ : ℝ} (hτ : τ < Real.pi) :
    ¬ AnalysisToolkit.IsExpTypeLE τ φ := by
  intro h
  set σ : ℝ := max τ (Real.pi / 2)
  have hσ0 : 0 < σ := lt_max_of_lt_right (by positivity)
  have hσπ : σ < Real.pi := max_lt hτ (by linarith [Real.pi_pos])
  have hmem : φ ∈ AnalysisToolkit.paleyWienerLp σ (ENNReal.ofReal p) :=
    ⟨hφ.1.1, h.mono (le_max_left _ _), hφ.1.2.2⟩
  set a : ℝ := Real.pi / σ with ha
  have ha0 : 0 < a := div_pos Real.pi_pos hσ0
  have hψ : (fun z ↦ φ (a * z)) ∈ PW p := by
    have h' := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hmem ha0.ne'
    rwa [abs_of_pos ha0, ha, div_mul_cancel₀ _ hσ0.ne'] at h'
  have h1 := hφ.2.2 _ hψ (by simp [hφ.2.1])
  have e : normPow p (fun z ↦ φ (a * z)) = a⁻¹ * normPow p φ := by
    simp only [normPow, ← Complex.ofReal_mul]
    rw [Measure.integral_comp_mul_left (fun y : ℝ ↦ ‖φ y‖ ^ p),
      abs_of_pos (inv_pos.2 ha0), smul_eq_mul]
  have hpos : 0 < normPow p φ := normPow_pos hp hφ.1 (by simp [hφ.2.1])
  have hlt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rwa [ha, one_lt_div hσ0])
  rw [e] at h1
  exact h1.not_gt (mul_lt_of_lt_one_left hpos hlt)

/-- **Lemma 2.3.** The solutions of (1.6) are real on the real line. -/
theorem IsExtremal.im_ofReal_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) (x : ℝ) :
    (φ x).im = 0 := by
  set ψ : ℂ → ℂ := (2⁻¹ : ℂ) • (φ + fun z ↦ conj (φ (conj z))) with hψ
  have hψm : ψ ∈ PW p := Submodule.smul_mem _ _
    (Submodule.add_mem _ hφ.1 (AnalysisToolkit.conj_conj_mem_paleyWienerLp hφ.1))
  have hre : ∀ y : ℝ, ψ y = ((φ y).re : ℂ) := fun y ↦ by
    simp only [hψ, Pi.smul_apply, Pi.add_apply, Complex.conj_ofReal, Complex.add_conj,
      smul_eq_mul]
    push_cast
    ring
  have hψ0 : ψ 0 = 1 := by
    rw [← Complex.ofReal_zero, hre, Complex.ofReal_zero, hφ.2.1, Complex.one_re,
      Complex.ofReal_one]
  have hle : ∀ y : ℝ, ‖ψ y‖ ^ p ≤ ‖φ y‖ ^ p := fun y ↦ by
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
    rw [hre, Complex.norm_real]
    exact Complex.abs_re_le_norm _
  have hi1 := integrable_norm_rpow_of_mem_PW hp hφ.1
  have hi2 := integrable_norm_rpow_of_mem_PW hp hψm
  have hzero : ∫ y : ℝ, (‖φ y‖ ^ p - ‖ψ y‖ ^ p) = 0 := by
    rw [integral_sub hi1 hi2]
    exact sub_eq_zero.2 (le_antisymm (hφ.2.2 ψ hψm hψ0) (integral_mono hi2 hi1 hle))
  have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.2 (hle y))
    (hi1.sub hi2)).1 hzero
  have heq := ((continuous_norm_rpow hp hφ.1).sub (continuous_norm_rpow hp hψm)).ae_eq_iff_eq
    volume continuous_zero |>.1 hae
  have h := sub_eq_zero.1 (congrFun heq x)
  rw [Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne', hre, Complex.norm_real] at h
  exact Complex.abs_re_eq_norm.1 h.symm

/-- The function `z ↦ φ(-z)` is a solution of (1.6) if `φ` is. -/
theorem IsExtremal.comp_neg (hφ : IsExtremal p φ) : IsExtremal p fun z ↦ φ (-z) := by
  have e : normPow p (fun z ↦ φ (-z)) = normPow p φ := by
    simp only [normPow, ← Complex.ofReal_neg]
    exact integral_neg_eq_self (fun y : ℝ ↦ ‖φ y‖ ^ p) volume
  exact ⟨comp_neg_mem_PW hφ.1, by simpa using hφ.2.1, fun f hf h ↦ e.trans_le (hφ.2.2 f hf h)⟩

/-- (1.2): the reproducing formula at the origin in `PW^2`. -/
theorem integral_mul_sinc (hf : f ∈ PW 2) :
    ∫ x : ℝ, f x * (Real.sinc (Real.pi * x) : ℂ) = f 0 := by
  have hf' : f ∈ AnalysisToolkit.paleyWienerLp Real.pi 2 := by
    rwa [PW, ENNReal.ofReal_ofNat] at hf
  obtain ⟨ψ, hψ, rfl⟩ := (AnalysisToolkit.mem_paleyWienerLp_two_iff Real.pi_pos.le).1 hf'
  rw [TauCeti.paleyWienerFunction_eq_integral_mul_conj_paleyWienerKernel Real.pi_pos.le hψ 0]
  simp only [kernel_ofReal, Complex.conj_ofReal]

/-- `∫ sinc² πx dx = 1`. -/
lemma integral_sinc_sq : ∫ x : ℝ, Real.sinc (Real.pi * x) ^ 2 = 1 := by
  have h := TauCeti.integral_norm_paleyWienerKernel_ofReal_sq Real.pi_pos.le 0
  rw [Complex.ofReal_zero, div_self Real.pi_ne_zero] at h
  simpa only [kernel_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- `x ↦ sinc πx` is in `L²(ℝ)`. -/
lemma memLp_sinc : MemLp (fun x : ℝ ↦ Real.sinc (Real.pi * x)) 2 := by
  have h : MemLp (fun x : ℝ ↦ TauCeti.paleyWienerKernel Real.pi 0 x) 2 := kernel_mem.2.2
  simpa only [kernel_ofReal, Complex.ofReal_re, RCLike.re_to_complex] using h.re

/-- `C_2 = 1`. -/
theorem pointConst_two : pointConst 2 = 1 := by
  refine le_antisymm (pointConst_le zero_le_one fun f hf ↦ ?_) ?_
  · have hfm : MemLp (fun x : ℝ ↦ ‖f x‖) 2 := by
      have h := hf.2.2.norm
      rwa [ENNReal.ofReal_ofNat] at h
    have h1 : ‖f 0‖ ≤ ∫ x : ℝ, ‖f x‖ * |Real.sinc (Real.pi * x)| := by
      rw [← integral_mul_sinc hf]
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hfm memLp_sinc.abs
    simp only [Pi.abs_apply, sq_abs, integral_sinc_sq, mul_one] at h2
    rw [Real.rpow_two, one_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans_eq ?_)
    simp only [normPow, Real.rpow_two]
  · have hm : TauCeti.paleyWienerKernel Real.pi 0 ∈ PW 2 := by
      rw [PW, ENNReal.ofReal_ofNat]
      exact kernel_mem
    have h := norm_rpow_le_pointConst_mul two_pos hm
    have h0 : TauCeti.paleyWienerKernel Real.pi 0 0 = 1 := by
      simpa using kernel_ofReal 0
    have e : normPow 2 (TauCeti.paleyWienerKernel Real.pi 0) = 1 := by
      simp only [normPow, kernel_ofReal, Complex.norm_real, Real.norm_eq_abs, Real.rpow_two,
        sq_abs, integral_sinc_sq]
    rwa [h0, norm_one, Real.one_rpow, e, mul_one] at h

end PointEval
