module
/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Modified by G. Du (2026): adapted for Lean 4.36.0 module hygiene.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup


@[expose] public section

namespace Tet

open MeasureTheory Filter
open scoped ENNReal Pointwise

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def T : Set E :=
  convexHull ℝ { !₂[(1 : ℝ), 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1] }

def Packing (X : Set E) : Prop :=
  X.PairwiseDisjoint (fun x => (x + ·) '' interior T)

noncomputable def upperDensity (X : Set E) : ℝ≥0∞ :=
  limsup (fun R : ℝ =>
    volume ((X + T) ∩ Metric.ball (0 : E) R) /
    volume (Metric.ball (0 : E) R)) atTop

noncomputable def deltaT : ℝ≥0∞ :=
  ⨆ X : Set E, ⨆ _ : Packing X, upperDensity X

end Tet
