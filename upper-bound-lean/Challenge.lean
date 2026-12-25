module
/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Modified by G. Du (2026): updated target bound to 367483 / 1000000.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-!
# Challenge: Upper Bound `δ_T(T) ≤ 367483 / 1000000` on the 3D Translative Packing Density of the Regular Tetrahedron

Defines the regular tetrahedron `T ⊂ ℝ³` as the convex hull of the four equidistant vertices
`(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)` in `EuclideanSpace ℝ (Fin 3)`, arbitrary
translative packings `Packing X`, upper Lebesgue packing density `upperDensity X`, and the
supremum translative packing density `deltaT`.

States the upper bound `deltaT ≤ 367483 / 1000000`, strictly improving `0.367565074`
(Houlberg 2026), `0.368333384` (Pütz 2016), and `0.374568355` (Dostert et al. *DCG* 2017).
-/

@[expose] public section

namespace Tet

open MeasureTheory Filter
open scoped ENNReal Pointwise

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Regular tetrahedron `T ⊂ ℝ³` with vertices `(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)`. -/
noncomputable def T : Set E :=
  convexHull ℝ { !₂[(1 : ℝ), 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1] }

/-- A set of translation vectors `X ⊆ ℝ³` forms a translative packing of `T` if the translates
`x + interior T` (`x ∈ X`) are pairwise disjoint. -/
def Packing (X : Set E) : Prop :=
  X.PairwiseDisjoint (fun x => (x + ·) '' interior T)

/-- Upper translative packing density of `X + T` measured via outer Lebesgue volume in
Euclidean balls `Metric.ball 0 R` as `R → ∞`. -/
noncomputable def upperDensity (X : Set E) : ℝ≥0∞ :=
  limsup (fun R : ℝ =>
    volume ((X + T) ∩ Metric.ball (0 : E) R) /
    volume (Metric.ball (0 : E) R)) atTop

/-- Supremum translative packing density `δ_T(T)` of the regular tetrahedron in `ℝ³`. -/
noncomputable def deltaT : ℝ≥0∞ :=
  ⨆ X : Set E, ⨆ _ : Packing X, upperDensity X

/-- Main upper bound `δ_T(T) ≤ 0.367483`. -/
theorem upper_bound : deltaT ≤ (367483 : ℝ≥0∞) / 1000000 := by
  sorry

/-- Combined upper bound strictly improving prior bounds. -/
theorem tet_beats_prior_records :
    deltaT ≤ (367483 : ℝ≥0∞) / 1000000 ∧
    deltaT < (367565074 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (368333384 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (374568355 : ℝ≥0∞) / 1000000000 := by
  sorry

end Tet
