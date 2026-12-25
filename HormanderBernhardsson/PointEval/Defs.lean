/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.PaleyWiener.PlancherelPolyaBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Point evaluation in Paley–Wiener spaces: definitions

`PW p` is the Paley–Wiener space `PW^p`, `0 < p < ∞`: the entire functions of exponential type at
most `π` whose restriction to `ℝ` is in `L^p(ℝ)`. `pointConst p` is the smallest constant `C_p` in
`|f(0)|^p ≤ C_p ∫ |f|^p`, and the solutions of the extremal problem (1.6) are the functions with
`IsExtremal p φ`.

This file is part of the formalization of O. F. Brevig, A. Chirre, J. Ortega-Cerdà, K. Seip, *Point
evaluation in Paley–Wiener spaces*, J. Anal. Math. 153 (2024), 595–670
(<https://github.com/joaquimortega/MR4802989>), reduced to what is used here. The numbers are those
of that paper; its (1.6) is (3) of the paper formalized here, and its (3.5) is (4).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PointEval

/-- The Paley–Wiener space `PW^p` of the paper: entire functions of exponential type at most `π`
with restriction to the real line in `L^p`. -/
noncomputable def PW (p : ℝ) : Submodule ℂ (ℂ → ℂ) :=
  AnalysisToolkit.paleyWienerLp Real.pi (ENNReal.ofReal p)

/-- The integral `‖f‖_p^p = ∫ |f(x)|^p dx` over the real line. -/
noncomputable def normPow (p : ℝ) (f : ℂ → ℂ) : ℝ := ∫ x : ℝ, ‖f x‖ ^ p

/-- The constant `C_p` of (1.1): the infimum of the constants `C ≥ 0` such that
`|f(0)|^p ≤ C ‖f‖_p^p` for all `f ∈ PW^p`. -/
noncomputable def pointConst (p : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ f ∈ PW p, ‖f 0‖ ^ p ≤ C * normPow p f}

/-- `φ` is a solution of the extremal problem (1.6): `φ ∈ PW^p`, `φ(0) = 1`, and the norm of `φ` is
the smallest one among the functions of `PW^p` with value `1` at the origin. -/
def IsExtremal (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  φ ∈ PW p ∧ φ 0 = 1 ∧ ∀ f ∈ PW p, f 0 = 1 → normPow p φ ≤ normPow p f

/-- The real zeros of `φ`. -/
def realZeros (φ : ℂ → ℂ) : Set ℝ := {t : ℝ | φ t = 0}

/-- The dual function `Φ = |φ|^{p-2} φ / ‖φ‖_p^p` of (3.4), on the real line. -/
noncomputable def dualFun (p : ℝ) (φ : ℂ → ℂ) (x : ℝ) : ℂ :=
  ((‖φ x‖ ^ (p - 2) / normPow p φ : ℝ) : ℂ) * φ x

/-- `t 0 < t 1 < …` are the positive zeros of `φ`, the zeros of `φ` are the points `± t n`, and
`t n → ∞`. The zeros `t_1, t_2, …` of the paper are `t 0, t 1, …`. -/
def IsZeroSeq (φ : ℂ → ℂ) (t : ℕ → ℝ) : Prop :=
  StrictMono t ∧ 0 < t 0 ∧ Filter.Tendsto t Filter.atTop Filter.atTop ∧
    ∀ z : ℂ, φ z = 0 ↔ ∃ n, z = t n ∨ z = -t n

end PointEval
