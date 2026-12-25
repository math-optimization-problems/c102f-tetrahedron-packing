module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_06

@[expose] public section

namespace Tet

private theorem c1_chk_48 : checkLeafEd 9 10 32 8 2 1 2 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_48 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 48 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 48)
    (htri : InTri2D (leafEdges 48) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 48 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 48 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 48 = ((4, 8, -1), (-4, -4, 1), (0, -8, 1)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 32 8 2 1 2 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_48
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_49 : checkLeafEd 5 6 16 8 2 1 2 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_49 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 49 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 49)
    (htri : InTri2D (leafEdges 49) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 49 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 49 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 49 = ((4, 8, -1), (-4, -4, 1), (0, -8, 1)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 16 8 2 1 2 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_49
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_50 : checkLeafEd 4 5 16 8 2 1 2 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_50 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 50 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 50)
    (htri : InTri2D (leafEdges 50) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 50 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 50 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 50 = ((0, 8, -1), (-4, -4, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 16 8 2 1 2 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_50
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_51 : checkLeafEd 5 6 16 8 2 1 2 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_51 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 51 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 51)
    (htri : InTri2D (leafEdges 51) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 51 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 51 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 51 = ((0, 8, -1), (-4, -4, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 16 8 2 1 2 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_51
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_52 : checkLeafEd 6 7 16 8 1 0 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_52 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 52 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 52)
    (htri : InTri2D (leafEdges 52) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 52 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 52 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 52 = ((0, 1, 0), (-4, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 16 8 1 0 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_52
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_53 : checkLeafEd 7 8 16 8 1 0 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_53 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 53 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 53)
    (htri : InTri2D (leafEdges 53) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 53 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 53 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 53 = ((0, 1, 0), (-4, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 8 1 0 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_53
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_54 : checkLeafEd 3 4 8 8 2 1 2 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_54 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 54 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 54)
    (htri : InTri2D (leafEdges 54) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 54 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 54 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 54 = ((4, 8, -1), (-4, -4, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 8 2 1 2 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_54
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_55 : checkLeafEd 2 3 8 32 8 8 12 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_55 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 55 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 55)
    (htri : InTri2D (leafEdges 55) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 55 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 55 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 55 = ((0, 1, 0), (-8, -40, 3), (4, 4, -1)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 32 8 8 12 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_55
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-40 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_56 : checkLeafEd 2 3 8 32 8 8 12 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_56 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 56 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 56)
    (htri : InTri2D (leafEdges 56) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 56 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 56 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 56 = ((8, 40, -3), (-8, -24, 3), (4, 4, -1)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 32 8 8 12 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_56
    (l0 := (((8 : ℝ) * p1 + (40 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-24 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_57 : checkLeafEd 2 3 8 16 4 4 6 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_57 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 57 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 57)
    (htri : InTri2D (leafEdges 57) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 57 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 57 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 57 = ((8, 24, -3), (-8, -16, 3), (4, 4, -1)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 16 4 4 6 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_57
    (l0 := (((8 : ℝ) * p1 + (24 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_58 : checkLeafEd 2 3 8 8 2 3 4 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_58 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 58 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 58)
    (htri : InTri2D (leafEdges 58) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 58 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 58 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 58 = ((0, 1, 0), (-2, -6, 1), (8, 16, -3)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 2 3 4 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_58
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-6 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_59 : checkLeafEd 2 3 8 8 2 2 4 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_59 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 59 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 59)
    (htri : InTri2D (leafEdges 59) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 59 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 59 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 59 = ((2, 6, -1), (-2, -4, 1), (4, 4, -1)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 8 2 2 4 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_59
    (l0 := (((2 : ℝ) * p1 + (6 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_60 : checkLeafEd 3 4 8 8 3 2 3 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_60 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 60 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 60)
    (htri : InTri2D (leafEdges 60) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 60 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 60 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 60 = ((0, 1, 0), (-8, -8, 3), (4, 0, -1)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 8 3 2 3 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_60
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_61 : checkLeafEd 6 7 16 8 3 3 4 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_61 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 61 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 61)
    (htri : InTri2D (leafEdges 61) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 61 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 61 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 61 = ((0, 1, 0), (-2, -4, 1), (8, 8, -3)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 16 8 3 3 4 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_61
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_62 : checkLeafEd 7 8 16 8 3 3 4 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_62 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 62 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 62)
    (htri : InTri2D (leafEdges 62) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 62 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 62 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 62 = ((0, 1, 0), (-2, -4, 1), (8, 8, -3)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 8 3 3 4 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_62
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_63 : checkLeafEd 3 4 8 8 2 2 3 2 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_63 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 63 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 63)
    (htri : InTri2D (leafEdges 63) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 63 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b3; norm_num] at hv_lo
  rw [show leafVHi 63 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b3; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 63 = ((-4, 0, 1), (-2, -4, 1), (4, 4, -1)) by unfold leafEdges leafEdges_b3; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 8 2 2 3 2 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_63
    (l0 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_03_neg {i : Nat} (hlo : 48 ≤ i) (hhi : i < 64)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 48 with
  | 0 =>
    have hi_eq : i = 48 := by omega
    subst hi_eq
    exact c1_leaf_neg_48 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 49 := by omega
    subst hi_eq
    exact c1_leaf_neg_49 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 50 := by omega
    subst hi_eq
    exact c1_leaf_neg_50 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 51 := by omega
    subst hi_eq
    exact c1_leaf_neg_51 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 52 := by omega
    subst hi_eq
    exact c1_leaf_neg_52 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 53 := by omega
    subst hi_eq
    exact c1_leaf_neg_53 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 54 := by omega
    subst hi_eq
    exact c1_leaf_neg_54 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 55 := by omega
    subst hi_eq
    exact c1_leaf_neg_55 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 56 := by omega
    subst hi_eq
    exact c1_leaf_neg_56 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 57 := by omega
    subst hi_eq
    exact c1_leaf_neg_57 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 58 := by omega
    subst hi_eq
    exact c1_leaf_neg_58 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 59 := by omega
    subst hi_eq
    exact c1_leaf_neg_59 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 60 := by omega
    subst hi_eq
    exact c1_leaf_neg_60 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 61 := by omega
    subst hi_eq
    exact c1_leaf_neg_61 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 62 := by omega
    subst hi_eq
    exact c1_leaf_neg_62 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 63 := by omega
    subst hi_eq
    exact c1_leaf_neg_63 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
