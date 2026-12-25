/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.PointEval.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions of the paper

The sequences of the paper are `x_1, x_2, …`; here they are functions on `ℕ`, and the index `n`
stands for the index `n + 1` of the paper, also for the equations `k = 1, 2, …`. So the number `n +
1/2` of the paper is `node n = (n + 1) + 1/2`.

The spaces `PW^p`, the constant `𝒞_p` (`PointEval.pointConst`), the extremal problem (3)
(`PointEval.IsExtremal`), the function `Φ` (`PointEval.dualFun 1 φ`) and the sequence of positive
zeros (`PointEval.IsZeroSeq`) are in `HormanderBernhardsson.PointEval.Defs`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace HB

/-- The space `ℓ²` of the paper: real square summable sequences. -/
abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The number `n + 1/2` of the paper, for the index `n + 1`. -/
noncomputable def node (n : ℕ) : ℝ := (n : ℝ) + 1 + 1 / 2

/-- The sum `C(a_1, …, a_r) = ∑_{n ∈ ℤ} 1 / ((n + a_1 + 1/2) ⋯ (n + a_r + 1/2))` of Lemma 3. -/
noncomputable def halfSum {r : ℕ} (a : Fin r → ℤ) : ℝ :=
  ∑' n : ℤ, ∏ i, 1 / ((n : ℝ) + a i + 1 / 2)

/-- The number `a_{k,n} = 1 / (n + k + 1/2) + 1 / (n - k + 1/2)`, for integers `k`, `n`. -/
noncomputable def coeff (k n : ℤ) : ℝ :=
  1 / ((n : ℝ) + k + 1 / 2) + 1 / ((n : ℝ) - k + 1 / 2)

/-- The matrix of `A`: the entry of row `k` and column `n` is `a_{k,n}`, `k, n ≥ 1`. -/
noncomputable def matA (k n : ℕ) : ℝ := coeff (k + 1) (n + 1)

/-- The matrix of `B`: `b_{n,k} = (1 - (2n+1)⁻²) / (π² (1 - (2k)⁻²)) a_{k,n}`, `k, n ≥ 1`. -/
noncomputable def matB (n k : ℕ) : ℝ :=
  (1 - 1 / (2 * ((n : ℝ) + 1) + 1) ^ 2) / (Real.pi ^ 2 * (1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2)) *
    coeff (k + 1) (n + 1)

/-- The bounded operator `T` of `ℓ²` has the matrix `M`: `(T x)_k = ∑_n M_{k,n} x_n` for all `x`. -/
def HasMatrix (T : L2Seq →L[ℝ] L2Seq) (M : ℕ → ℕ → ℝ) : Prop :=
  ∀ (x : L2Seq) (k : ℕ), HasSum (fun n ↦ M k n * x n) (T x k)

/-- The right-hand side of (8): `w_k = (1/π) ∫_{-1/2}^{1/2} cos πx / (x - k)² dx`. -/
noncomputable def rhs (k : ℕ) : ℝ :=
  1 / Real.pi * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) / (x - ((k : ℝ) + 1)) ^ 2

/-- Equation (8) for the sequence `δ`, for all `k ≥ 1`. The convergence of the series is part of the
statement. -/
def IsSolution (δ : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, HasSum (fun n ↦ ∫ y in (0 : ℝ)..δ n, Real.cos (Real.pi * y) *
    (1 / (node n - y - ((k : ℝ) + 1)) + 1 / (node n - y + ((k : ℝ) + 1)))) (rhs k)

/-- The nonlinear part of (8): the sequence `Q ξ` of (9). -/
noncomputable def nonlin (ξ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' n, ∫ y in (0 : ℝ)..ξ n,
    (Real.cos (Real.pi * y) / (node n - y + ((k : ℝ) + 1)) - 1 / (node n + ((k : ℝ) + 1)) +
      (Real.cos (Real.pi * y) / (node n - y - ((k : ℝ) + 1)) - 1 / (node n - ((k : ℝ) + 1))))

open scoped Classical in
/-- A sequence as an element of `ℓ²`; it is `0` if the sequence is not square summable. -/
noncomputable def toL2 (f : ℕ → ℝ) : L2Seq := if h : Memℓp f 2 then ⟨f, h⟩ else 0

/-- The map `G x = -B Q(x + B w)` of Section 4. -/
noncomputable def fixMap (B : L2Seq →L[ℝ] L2Seq) (w x : L2Seq) : L2Seq :=
  -B (toL2 (nonlin (x + B w : L2Seq)))

/-- The ball `K` of Section 4: the sequences with norm at most `0.042`. -/
noncomputable def ballK : Set L2Seq := {x | ‖x‖ ≤ 0.042}

/-- The function `Ψ(x) = -‖φ‖₁⁻¹ sgn cos πx` of Section 2. -/
noncomputable def squareFun (φ : ℂ → ℂ) (x : ℝ) : ℂ :=
  ((-(SignType.sign (Real.cos (Real.pi * x)) : ℝ) / PointEval.normPow 1 φ : ℝ) : ℂ)

/-- The difference `Φ - Ψ` of Section 2. -/
noncomputable def diffFun (φ : ℂ → ℂ) (x : ℝ) : ℂ := PointEval.dualFun 1 φ x - squareFun φ x

/-- The product (5) for the sequence `t`: `∏ (1 - z² / t_n²)`. -/
noncomputable def zeroProd (t : ℕ → ℝ) (z : ℂ) : ℂ := ∏' n, (1 - z ^ 2 / (t n : ℂ) ^ 2)

/-- `φ` has the form (5) for the sequence `t`: `0 < t_1 < t_2 < ⋯` and `φ(z) = ∏ (1 - z² / t_n²)`.
-/
def HasForm (φ : ℂ → ℂ) (t : ℕ → ℝ) : Prop :=
  0 < t 0 ∧ StrictMono t ∧ ∀ z : ℂ, HasProd (fun n ↦ 1 - z ^ 2 / (t n : ℂ) ^ 2) (φ z)

end HB
