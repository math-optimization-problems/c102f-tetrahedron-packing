module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_02

@[expose] public section

namespace Tet

private theorem c1_chk_96 : checkLeafEd 3 4 8 32 31 28 32 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_96 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 96 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 96)
    (htri : InTri2D (leafEdges 96) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 96 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 96 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 96 = ((0, 1, 0), (-1, -2, 1), (8, -16, -7)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 32 31 28 32 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_96
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (-16 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_97 : checkLeafEd 3 4 8 32 30 28 31 2 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_97 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 97 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 97)
    (htri : InTri2D (leafEdges 97) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 97 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 97 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 97 = ((-8, 16, 7), (-1, -2, 1), (8, 0, -7)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 32 30 28 31 2 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_97
    (l0 := (((-8 : ℝ) * p1 + (16 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (0 : ℝ) * p2 + (-7 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_98 : checkLeafEd 3 4 8 16 14 14 15 2 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_98 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 98 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 98)
    (htri : InTri2D (leafEdges 98) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 98 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 98 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 98 = ((-8, 0, 7), (-1, -2, 1), (8, 8, -7)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 16 14 14 15 2 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_98
    (l0 := (((-8 : ℝ) * p1 + (0 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_99 : checkLeafEd 3 4 8 8 6 6 7 2 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_99 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 99 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 99)
    (htri : InTri2D (leafEdges 99) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 99 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 99 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 99 = ((-4, 0, 3), (-1, -2, 1), (4, 4, -3)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 8 6 6 7 2 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_99
    (l0 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_100 : checkLeafEd 2 3 8 8 4 4 5 1 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_100 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 100 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 100)
    (htri : InTri2D (leafEdges 100) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 100 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 100 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 100 = ((-2, 0, 1), (0, -8, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 4 4 5 1 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_100
    (l0 := (((-2 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_101 : checkLeafEd 4 5 16 8 4 4 5 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_101 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 101 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 101)
    (htri : InTri2D (leafEdges 101) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 101 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 101 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 101 = ((0, 8, -1), (-4, -8, 3), (2, 2, -1)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 16 8 4 4 5 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_101
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_102 : checkLeafEd 5 6 16 8 4 4 5 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_102 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 102 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 102)
    (htri : InTri2D (leafEdges 102) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 102 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 102 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 102 = ((0, 8, -1), (-4, -8, 3), (2, 2, -1)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 16 8 4 4 5 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_102
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_103 : checkLeafEd 8 9 32 16 10 10 11 4 2 3 = true := by decide +kernel

private theorem c1_leaf_neg_103 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 103 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 103)
    (htri : InTri2D (leafEdges 103) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 103 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 103 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 103 = ((-2, 0, 1), (-8, -16, 7), (8, 8, -5)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 16 10 10 11 4 2 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_103
    (l0 := (((-2 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_104 : checkLeafEd 9 10 32 16 10 10 11 4 2 3 = true := by decide +kernel

private theorem c1_leaf_neg_104 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 104 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 104)
    (htri : InTri2D (leafEdges 104) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 104 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 104 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 104 = ((-2, 0, 1), (-8, -16, 7), (8, 8, -5)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 32 16 10 10 11 4 2 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_104
    (l0 := (((-2 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_105 : checkLeafEd 4 5 16 16 10 11 12 4 3 4 = true := by decide +kernel

private theorem c1_leaf_neg_105 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 105 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 105)
    (htri : InTri2D (leafEdges 105) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 105 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 105 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 105 = ((-2, 0, 1), (0, -4, 1), (8, 16, -7)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 16 16 10 11 12 4 3 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_105
    (l0 := (((-2 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_106 : checkLeafEd 5 6 16 8 5 5 6 2 1 2 = true := by decide +kernel

private theorem c1_leaf_neg_106 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 106 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 106)
    (htri : InTri2D (leafEdges 106) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 106 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 106 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 106 = ((-2, 0, 1), (0, -4, 1), (8, 8, -5)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 16 8 5 5 6 2 1 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_106
    (l0 := (((-2 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_107 : checkLeafEd 8 9 32 8 4 5 5 2 1 2 = true := by decide +kernel

private theorem c1_leaf_neg_107 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 107 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 107)
    (htri : InTri2D (leafEdges 107) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 107 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 107 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 107 = ((-8, -8, 5), (0, -4, 1), (4, 8, -3)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 8 4 5 5 2 1 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_107
    (l0 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l1 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_108 : checkLeafEd 9 10 32 8 4 5 5 2 1 2 = true := by decide +kernel

private theorem c1_leaf_neg_108 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 108 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 108)
    (htri : InTri2D (leafEdges 108) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 108 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 108 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 108 = ((-8, -8, 5), (0, -4, 1), (4, 8, -3)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 32 8 4 5 5 2 1 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_108
    (l0 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l1 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_109 : checkLeafEd 5 6 16 8 4 5 5 2 1 2 = true := by decide +kernel

private theorem c1_leaf_neg_109 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 109 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 109)
    (htri : InTri2D (leafEdges 109) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 109 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 109 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 109 = ((-8, -8, 5), (0, -4, 1), (4, 8, -3)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 16 8 4 5 5 2 1 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_109
    (l0 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l1 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_110 : checkLeafEd 6 7 16 4 2 2 3 1 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_110 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 110 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 110)
    (htri : InTri2D (leafEdges 110) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 110 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 110 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 110 = ((-2, 0, 1), (0, -4, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 16 4 2 2 3 1 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_110
    (l0 := (((-2 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_111 : checkLeafEd 7 8 16 4 2 2 3 1 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_111 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 111 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 111)
    (htri : InTri2D (leafEdges 111) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 111 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b6; norm_num] at hv_lo
  rw [show leafVHi 111 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b6; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 111 = ((-2, 0, 1), (0, -4, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b6; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 4 2 2 3 1 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_111
    (l0 := (((-2 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_06_neg {i : Nat} (hlo : 96 ≤ i) (hhi : i < 112)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 96 with
  | 0 =>
    have hi_eq : i = 96 := by omega
    subst hi_eq
    exact c1_leaf_neg_96 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 97 := by omega
    subst hi_eq
    exact c1_leaf_neg_97 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 98 := by omega
    subst hi_eq
    exact c1_leaf_neg_98 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 99 := by omega
    subst hi_eq
    exact c1_leaf_neg_99 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 100 := by omega
    subst hi_eq
    exact c1_leaf_neg_100 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 101 := by omega
    subst hi_eq
    exact c1_leaf_neg_101 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 102 := by omega
    subst hi_eq
    exact c1_leaf_neg_102 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 103 := by omega
    subst hi_eq
    exact c1_leaf_neg_103 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 104 := by omega
    subst hi_eq
    exact c1_leaf_neg_104 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 105 := by omega
    subst hi_eq
    exact c1_leaf_neg_105 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 106 := by omega
    subst hi_eq
    exact c1_leaf_neg_106 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 107 := by omega
    subst hi_eq
    exact c1_leaf_neg_107 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 108 := by omega
    subst hi_eq
    exact c1_leaf_neg_108 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 109 := by omega
    subst hi_eq
    exact c1_leaf_neg_109 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 110 := by omega
    subst hi_eq
    exact c1_leaf_neg_110 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 111 := by omega
    subst hi_eq
    exact c1_leaf_neg_111 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
