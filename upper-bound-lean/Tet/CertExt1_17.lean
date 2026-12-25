module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_11

@[expose] public section

namespace Tet

private theorem c1_chk_272 : checkLeafEd 7 8 8 4 4 3 4 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_272 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 272 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 272)
    (htri : InTri2D (leafEdges 272) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 272 = ((7 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b17; norm_num] at hv_lo
  rw [show leafVHi 272 = (1 : ℝ) by unfold leafVHi leafVHi_b17; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 272 = ((0, 4, -3), (-1, -1, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b17; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 8 4 4 3 4 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_272
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((7 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((8 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_17_neg {i : Nat} (hlo : 272 ≤ i) (hhi : i < 273)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 272 with
  | 0 =>
    have hi_eq : i = 272 := by omega
    subst hi_eq
    exact c1_leaf_neg_272 hy0 hv_lo hv_hi htri
  | _ + 1 => omega

end Tet
