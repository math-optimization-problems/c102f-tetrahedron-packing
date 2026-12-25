module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_10

@[expose] public section

namespace Tet

private theorem c1_chk_112 : checkLeafEd 2 3 8 4 2 2 3 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_112 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 112 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 112)
    (htri : InTri2D (leafEdges 112) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 112 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 112 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 112 = ((0, 4, -1), (-1, -2, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 4 2 2 3 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_112
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_113 : checkLeafEd 3 4 8 4 2 2 3 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_113 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 113 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 113)
    (htri : InTri2D (leafEdges 113) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 113 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 113 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 113 = ((0, 4, -1), (-1, -2, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 4 2 2 3 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_113
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_114 : checkLeafEd 0 1 4 2 2 1 2 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_114 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 114 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 114)
    (htri : InTri2D (leafEdges 114) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 114 = (0 : ℝ) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 114 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 114 = ((1, 2, -1), (-1, -1, 1), (0, -2, 1)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 4 2 2 1 2 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_114
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_115 : checkLeafEd 2 3 8 4 4 2 3 1 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_115 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 115 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 115)
    (htri : InTri2D (leafEdges 115) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 115 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 115 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 115 = ((1, 2, -1), (0, 4, -1), (-2, -6, 3)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 4 4 2 3 1 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_115
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l2 := (((-2 : ℝ) * p1 + (-6 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_116 : checkLeafEd 3 4 8 4 4 2 3 1 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_116 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 116 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 116)
    (htri : InTri2D (leafEdges 116) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 116 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 116 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 116 = ((1, 2, -1), (0, 4, -1), (-2, -6, 3)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 4 4 2 3 1 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_116
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l2 := (((-2 : ℝ) * p1 + (-6 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_117 : checkLeafEd 4 5 16 8 7 6 7 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_117 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 117 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 117)
    (htri : InTri2D (leafEdges 117) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 117 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 117 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 117 = ((1, 2, -1), (-8, -8, 7), (0, -4, 1)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 16 8 7 6 7 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_117
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_118 : checkLeafEd 10 11 32 8 7 6 7 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_118 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 118 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 118)
    (htri : InTri2D (leafEdges 118) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 118 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 118 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 118 = ((1, 2, -1), (-8, -8, 7), (0, -4, 1)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 32 8 7 6 7 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_118
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_119 : checkLeafEd 11 12 32 8 7 6 7 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_119 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 119 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 119)
    (htri : InTri2D (leafEdges 119) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 119 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 119 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 119 = ((1, 2, -1), (-8, -8, 7), (0, -4, 1)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 11 12 32 8 7 6 7 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_119
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((12 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_120 : checkLeafEd 4 5 16 8 8 7 7 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_120 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 120 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 120)
    (htri : InTri2D (leafEdges 120) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 120 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 120 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 120 = ((8, 8, -7), (-4, 0, 3), (0, -4, 1)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 16 8 8 7 7 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_120
    (l0 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_121 : checkLeafEd 10 11 32 16 15 14 14 3 4 2 = true := by decide +kernel

private theorem c1_leaf_neg_121 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 121 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 121)
    (htri : InTri2D (leafEdges 121) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 121 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 121 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 121 = ((8, 8, -7), (-4, 0, 3), (-8, -16, 9)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 32 16 15 14 14 3 4 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_121
    (l0 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_122 : checkLeafEd 11 12 32 16 15 14 14 3 4 2 = true := by decide +kernel

private theorem c1_leaf_neg_122 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 122 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 122)
    (htri : InTri2D (leafEdges 122) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 122 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 122 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 122 = ((8, 8, -7), (-4, 0, 3), (-8, -16, 9)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 11 12 32 16 15 14 14 3 4 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_122
    (l0 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((12 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_123 : checkLeafEd 10 11 32 16 16 14 15 4 4 3 = true := by decide +kernel

private theorem c1_leaf_neg_123 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 123 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 123)
    (htri : InTri2D (leafEdges 123) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 123 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 123 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 123 = ((8, 16, -9), (-4, 0, 3), (0, -4, 1)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 32 16 16 14 15 4 4 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_123
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_124 : checkLeafEd 11 12 32 16 16 14 15 4 4 3 = true := by decide +kernel

private theorem c1_leaf_neg_124 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 124 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 124)
    (htri : InTri2D (leafEdges 124) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 124 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 124 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 124 = ((8, 16, -9), (-4, 0, 3), (0, -4, 1)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 11 12 32 16 16 14 15 4 4 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_124
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((12 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_125 : checkLeafEd 2 3 8 8 8 7 8 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_125 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 125 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 125)
    (htri : InTri2D (leafEdges 125) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 125 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 125 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 125 = ((1, 2, -1), (-1, -1, 1), (0, -8, 1)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 8 7 8 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_125
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_126 : checkLeafEd 4 5 16 8 8 7 8 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_126 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 126 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 126)
    (htri : InTri2D (leafEdges 126) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 126 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 126 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 126 = ((0, 8, -1), (-1, -1, 1), (4, 0, -3)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 16 8 8 7 8 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_126
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_127 : checkLeafEd 10 11 32 16 15 14 15 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_127 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 127 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 127)
    (htri : InTri2D (leafEdges 127) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 127 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b7; norm_num] at hv_lo
  rw [show leafVHi 127 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b7; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 127 = ((0, 8, -1), (-16, -16, 15), (4, 0, -3)) by unfold leafEdges leafEdges_b7; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 32 16 15 14 15 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_127
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (-16 : ℝ) * p2 + (15 : ℝ)) / (1 : ℝ)))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_07_neg {i : Nat} (hlo : 112 ≤ i) (hhi : i < 128)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 112 with
  | 0 =>
    have hi_eq : i = 112 := by omega
    subst hi_eq
    exact c1_leaf_neg_112 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 113 := by omega
    subst hi_eq
    exact c1_leaf_neg_113 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 114 := by omega
    subst hi_eq
    exact c1_leaf_neg_114 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 115 := by omega
    subst hi_eq
    exact c1_leaf_neg_115 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 116 := by omega
    subst hi_eq
    exact c1_leaf_neg_116 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 117 := by omega
    subst hi_eq
    exact c1_leaf_neg_117 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 118 := by omega
    subst hi_eq
    exact c1_leaf_neg_118 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 119 := by omega
    subst hi_eq
    exact c1_leaf_neg_119 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 120 := by omega
    subst hi_eq
    exact c1_leaf_neg_120 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 121 := by omega
    subst hi_eq
    exact c1_leaf_neg_121 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 122 := by omega
    subst hi_eq
    exact c1_leaf_neg_122 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 123 := by omega
    subst hi_eq
    exact c1_leaf_neg_123 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 124 := by omega
    subst hi_eq
    exact c1_leaf_neg_124 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 125 := by omega
    subst hi_eq
    exact c1_leaf_neg_125 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 126 := by omega
    subst hi_eq
    exact c1_leaf_neg_126 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 127 := by omega
    subst hi_eq
    exact c1_leaf_neg_127 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
