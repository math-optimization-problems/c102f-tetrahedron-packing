module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_13

@[expose] public section

namespace Tet

private theorem c1_chk_64 : checkLeafEd 2 3 8 8 4 2 4 1 2 0 = true := by decide +kernel

private theorem c1_leaf_neg_64 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 64 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 64)
    (htri : InTri2D (leafEdges 64) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 64 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 64 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 64 = ((2, 4, -1), (-2, -2, 1), (-4, -12, 3)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 4 2 4 1 2 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_64
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((-4 : ℝ) * p1 + (-12 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_65 : checkLeafEd 2 3 8 8 4 2 4 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_65 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 65 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 65)
    (htri : InTri2D (leafEdges 65) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 65 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 65 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 65 = ((4, 12, -3), (-2, -2, 1), (0, -4, 1)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 4 2 4 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_65
    (l0 := (((4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_66 : checkLeafEd 6 7 16 4 2 1 2 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_66 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 66 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 66)
    (htri : InTri2D (leafEdges 66) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 66 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 66 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 66 = ((2, 4, -1), (-2, -2, 1), (0, -4, 1)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 16 4 2 1 2 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_66
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_67 : checkLeafEd 7 8 16 4 2 1 2 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_67 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 67 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 67)
    (htri : InTri2D (leafEdges 67) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 67 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 67 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 67 = ((2, 4, -1), (-2, -2, 1), (0, -4, 1)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 4 2 1 2 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_67
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_68 : checkLeafEd 2 3 8 8 3 2 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_68 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 68 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 68)
    (htri : InTri2D (leafEdges 68) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 68 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 68 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 68 = ((0, 4, -1), (-4, -8, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 3 2 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_68
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_69 : checkLeafEd 6 7 16 8 3 2 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_69 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 69 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 69)
    (htri : InTri2D (leafEdges 69) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 69 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 69 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 69 = ((0, 4, -1), (-4, -8, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 16 8 3 2 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_69
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_70 : checkLeafEd 7 8 16 8 3 2 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_70 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 70 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 70)
    (htri : InTri2D (leafEdges 70) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 70 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 70 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 70 = ((0, 4, -1), (-4, -8, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 8 3 2 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_70
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_71 : checkLeafEd 2 3 8 8 4 3 4 4 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_71 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 71 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 71)
    (htri : InTri2D (leafEdges 71) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 71 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 71 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 71 = ((4, 8, -3), (-2, -2, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 4 3 4 4 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_71
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_72 : checkLeafEd 6 7 16 8 4 3 4 3 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_72 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 72 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 72)
    (htri : InTri2D (leafEdges 72) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 72 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 72 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 72 = ((4, 8, -3), (-2, -2, 1), (0, -8, 3)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 16 8 4 3 4 3 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_72
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_73 : checkLeafEd 7 8 16 8 4 3 4 3 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_73 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 73 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 73)
    (htri : InTri2D (leafEdges 73) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 73 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 73 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 73 = ((4, 8, -3), (-2, -2, 1), (0, -8, 3)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 8 4 3 4 3 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_73
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_74 : checkLeafEd 6 7 16 8 4 3 4 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_74 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 74 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 74)
    (htri : InTri2D (leafEdges 74) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 74 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 74 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 74 = ((0, 8, -3), (-2, -2, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 16 8 4 3 4 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_74
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_75 : checkLeafEd 14 15 32 16 7 6 8 7 6 6 = true := by decide +kernel

private theorem c1_leaf_neg_75 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 75 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 75)
    (htri : InTri2D (leafEdges 75) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 75 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 75 = ((15 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 75 = ((0, 8, -3), (-8, -16, 7), (1, 0, 0)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 14 15 32 16 7 6 8 7 6 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_75
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((14 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((15 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((15 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_76 : checkLeafEd 15 16 32 16 7 6 8 7 6 6 = true := by decide +kernel

private theorem c1_leaf_neg_76 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 76 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 76)
    (htri : InTri2D (leafEdges 76) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 76 = ((15 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 76 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 76 = ((0, 8, -3), (-8, -16, 7), (1, 0, 0)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 15 16 32 16 7 6 8 7 6 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_76
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((15 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((15 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((16 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_77 : checkLeafEd 7 8 16 16 8 7 8 8 7 6 = true := by decide +kernel

private theorem c1_leaf_neg_77 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 77 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 77)
    (htri : InTri2D (leafEdges 77) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 77 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 77 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 77 = ((8, 16, -7), (-2, -2, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 16 8 7 8 8 7 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_77
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_78 : checkLeafEd 0 1 4 8 4 4 6 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_78 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 78 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 78)
    (htri : InTri2D (leafEdges 78) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 78 = (0 : ℝ) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 78 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 78 = ((0, 1, 0), (-4, -12, 3), (2, 2, -1)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 4 8 4 4 6 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_78
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-12 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_79 : checkLeafEd 0 1 4 16 8 8 12 3 2 0 = true := by decide +kernel

private theorem c1_leaf_neg_79 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 79 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 79)
    (htri : InTri2D (leafEdges 79) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 79 = (0 : ℝ) by unfold leafVLo leafVLo_b4; norm_num] at hv_lo
  rw [show leafVHi 79 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b4; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 79 = ((4, 12, -3), (-12, -28, 9), (2, 2, -1)) by unfold leafEdges leafEdges_b4; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 4 16 8 8 12 3 2 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_79
    (l0 := (((4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-12 : ℝ) * p1 + (-28 : ℝ) * p2 + (9 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_04_neg {i : Nat} (hlo : 64 ≤ i) (hhi : i < 80)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 64 with
  | 0 =>
    have hi_eq : i = 64 := by omega
    subst hi_eq
    exact c1_leaf_neg_64 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 65 := by omega
    subst hi_eq
    exact c1_leaf_neg_65 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 66 := by omega
    subst hi_eq
    exact c1_leaf_neg_66 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 67 := by omega
    subst hi_eq
    exact c1_leaf_neg_67 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 68 := by omega
    subst hi_eq
    exact c1_leaf_neg_68 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 69 := by omega
    subst hi_eq
    exact c1_leaf_neg_69 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 70 := by omega
    subst hi_eq
    exact c1_leaf_neg_70 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 71 := by omega
    subst hi_eq
    exact c1_leaf_neg_71 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 72 := by omega
    subst hi_eq
    exact c1_leaf_neg_72 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 73 := by omega
    subst hi_eq
    exact c1_leaf_neg_73 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 74 := by omega
    subst hi_eq
    exact c1_leaf_neg_74 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 75 := by omega
    subst hi_eq
    exact c1_leaf_neg_75 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 76 := by omega
    subst hi_eq
    exact c1_leaf_neg_76 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 77 := by omega
    subst hi_eq
    exact c1_leaf_neg_77 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 78 := by omega
    subst hi_eq
    exact c1_leaf_neg_78 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 79 := by omega
    subst hi_eq
    exact c1_leaf_neg_79 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
