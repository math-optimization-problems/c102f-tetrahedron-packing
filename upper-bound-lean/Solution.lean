module
/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Modified by G. Du (2026): connected to degree-34 proof of 367483 / 1000000.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/

public import Tet.Defs
import Tet


@[expose] public section

namespace Tet

open scoped ENNReal

theorem upper_bound : deltaT ≤ (367483 : ℝ≥0∞) / 1000000 :=
  upper_bound_proof

theorem tet_beats_prior_records :
    deltaT ≤ (367483 : ℝ≥0∞) / 1000000 ∧
    deltaT < (367565074 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (368333384 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (374568355 : ℝ≥0∞) / 1000000000 :=
  tet_beats_prior_records_proof

end Tet
