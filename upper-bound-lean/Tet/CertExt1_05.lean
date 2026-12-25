module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_12

@[expose] public section

namespace Tet

private theorem c1_chk_80 : checkLeafEd 0 1 4 16 8 8 12 4 3 0 = true := by decide +kernel

private theorem c1_leaf_neg_80 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 80 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 80)
    (htri : InTri2D (leafEdges 80) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 80 = (0 : ℝ) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 80 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 80 = ((12, 28, -9), (-4, -8, 3), (2, 2, -1)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 4 16 8 8 12 4 3 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_80
    (l0 := (((12 : ℝ) * p1 + (28 : ℝ) * p2 + (-9 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_81 : checkLeafEd 0 1 4 4 2 3 4 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_81 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 81 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 81)
    (htri : InTri2D (leafEdges 81) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 81 = (0 : ℝ) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 81 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 81 = ((0, 1, 0), (-1, -3, 1), (4, 8, -3)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 4 4 2 3 4 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_81
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-3 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_82 : checkLeafEd 0 1 4 4 2 2 4 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_82 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 82 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 82)
    (htri : InTri2D (leafEdges 82) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 82 = (0 : ℝ) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 82 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 82 = ((1, 3, -1), (-1, -2, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 4 4 2 2 4 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_82
    (l0 := (((1 : ℝ) * p1 + (3 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_83 : checkLeafEd 2 3 8 8 5 4 6 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_83 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 83 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 83)
    (htri : InTri2D (leafEdges 83) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 83 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 83 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 83 = ((0, 1, 0), (-4, -8, 3), (2, 0, -1)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 5 4 6 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_83
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_84 : checkLeafEd 2 3 8 8 6 5 6 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_84 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 84 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 84)
    (htri : InTri2D (leafEdges 84) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 84 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 84 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 84 = ((4, 8, -3), (-4, -4, 3), (0, -8, 1)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 6 5 6 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_84
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_85 : checkLeafEd 4 5 16 16 11 10 12 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_85 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 85 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 85)
    (htri : InTri2D (leafEdges 85) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 85 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 85 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 85 = ((0, 8, -1), (-8, -16, 7), (2, 0, -1)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 16 16 11 10 12 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_85
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_86 : checkLeafEd 4 5 16 16 12 11 12 4 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_86 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 86 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 86)
    (htri : InTri2D (leafEdges 86) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 86 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 86 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 86 = ((8, 16, -7), (-4, -4, 3), (2, 0, -1)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 16 16 12 11 12 4 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_86
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_87 : checkLeafEd 5 6 16 8 6 5 6 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_87 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 87 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 87)
    (htri : InTri2D (leafEdges 87) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 87 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 87 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 87 = ((0, 8, -1), (-4, -4, 3), (2, 0, -1)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 16 8 6 5 6 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_87
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_88 : checkLeafEd 6 7 16 8 6 4 5 2 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_88 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 88 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 88)
    (htri : InTri2D (leafEdges 88) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 88 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 88 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 88 = ((0, 1, 0), (-8, -4, 5), (2, 0, -1)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 16 8 6 4 5 2 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_88
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-4 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_89 : checkLeafEd 7 8 16 8 6 4 5 2 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_89 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 89 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 89)
    (htri : InTri2D (leafEdges 89) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 89 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 89 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 89 = ((0, 1, 0), (-8, -4, 5), (2, 0, -1)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 8 6 4 5 2 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_89
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-4 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_90 : checkLeafEd 3 4 8 8 6 5 6 2 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_90 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 90 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 90)
    (htri : InTri2D (leafEdges 90) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 90 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 90 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 90 = ((0, 1, 0), (-4, -4, 3), (8, 4, -5)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 8 6 5 6 2 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_90
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_91 : checkLeafEd 2 3 8 8 7 6 8 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_91 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 91 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 91)
    (htri : InTri2D (leafEdges 91) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 91 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 91 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 91 = ((0, 1, 0), (-1, -2, 1), (4, 0, -3)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 7 6 8 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_91
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_92 : checkLeafEd 2 3 8 8 6 6 7 1 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_92 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 92 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 92)
    (htri : InTri2D (leafEdges 92) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 92 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 92 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 92 = ((-4, 0, 3), (0, -8, 1), (4, 4, -3)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 6 6 7 1 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_92
    (l0 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_93 : checkLeafEd 4 5 16 8 6 6 7 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_93 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 93 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 93)
    (htri : InTri2D (leafEdges 93) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 93 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 93 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 93 = ((0, 8, -1), (-1, -2, 1), (4, 4, -3)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 16 8 6 6 7 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_93
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_94 : checkLeafEd 5 6 16 8 6 6 7 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_94 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 94 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 94)
    (htri : InTri2D (leafEdges 94) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 94 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 94 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 94 = ((0, 8, -1), (-1, -2, 1), (4, 4, -3)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 16 8 6 6 7 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_94
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_95 : checkLeafEd 3 4 8 8 7 6 7 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_95 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 95 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 95)
    (htri : InTri2D (leafEdges 95) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 95 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b5; norm_num] at hv_lo
  rw [show leafVHi 95 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b5; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 95 = ((0, 1, 0), (-8, -8, 7), (4, 0, -3)) by unfold leafEdges leafEdges_b5; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 8 7 6 7 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_95
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_05_neg {i : Nat} (hlo : 80 ≤ i) (hhi : i < 96)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 80 with
  | 0 =>
    have hi_eq : i = 80 := by omega
    subst hi_eq
    exact c1_leaf_neg_80 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 81 := by omega
    subst hi_eq
    exact c1_leaf_neg_81 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 82 := by omega
    subst hi_eq
    exact c1_leaf_neg_82 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 83 := by omega
    subst hi_eq
    exact c1_leaf_neg_83 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 84 := by omega
    subst hi_eq
    exact c1_leaf_neg_84 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 85 := by omega
    subst hi_eq
    exact c1_leaf_neg_85 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 86 := by omega
    subst hi_eq
    exact c1_leaf_neg_86 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 87 := by omega
    subst hi_eq
    exact c1_leaf_neg_87 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 88 := by omega
    subst hi_eq
    exact c1_leaf_neg_88 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 89 := by omega
    subst hi_eq
    exact c1_leaf_neg_89 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 90 := by omega
    subst hi_eq
    exact c1_leaf_neg_90 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 91 := by omega
    subst hi_eq
    exact c1_leaf_neg_91 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 92 := by omega
    subst hi_eq
    exact c1_leaf_neg_92 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 93 := by omega
    subst hi_eq
    exact c1_leaf_neg_93 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 94 := by omega
    subst hi_eq
    exact c1_leaf_neg_94 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 95 := by omega
    subst hi_eq
    exact c1_leaf_neg_95 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
