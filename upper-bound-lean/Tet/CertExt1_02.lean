module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_15

@[expose] public section

namespace Tet

private theorem c1_chk_32 : checkLeafEd 10 11 32 16 2 1 2 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_32 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 32 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 32)
    (htri : InTri2D (leafEdges 32) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 32 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 32 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 32 = ((0, 16, -1), (-8, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 32 16 2 1 2 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_32
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_33 : checkLeafEd 22 23 64 32 3 2 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_33 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 33 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 33)
    (htri : InTri2D (leafEdges 33) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 33 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 33 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 33 = ((0, 16, -1), (-16, -32, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 22 23 64 32 3 2 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_33
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (-32 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((22 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_34 : checkLeafEd 23 24 64 32 3 2 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_34 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 34 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 34)
    (htri : InTri2D (leafEdges 34) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 34 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 34 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 34 = ((0, 16, -1), (-16, -32, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 64 32 3 2 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_34
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (-32 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_35 : checkLeafEd 22 23 64 32 4 3 4 3 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_35 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 35 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 35)
    (htri : InTri2D (leafEdges 35) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 35 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 35 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 35 = ((16, 32, -3), (-8, -8, 1), (0, -32, 3)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 22 23 64 32 4 3 4 3 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_35
    (l0 := (((16 : ℝ) * p1 + (32 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-32 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((22 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_36 : checkLeafEd 23 24 64 32 4 3 4 3 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_36 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 36 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 36)
    (htri : InTri2D (leafEdges 36) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 36 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 36 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 36 = ((16, 32, -3), (-8, -8, 1), (0, -32, 3)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 64 32 4 3 4 3 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_36
    (l0 := (((16 : ℝ) * p1 + (32 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-32 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_37 : checkLeafEd 44 45 128 32 4 3 4 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_37 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 37 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 37)
    (htri : InTri2D (leafEdges 37) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 37 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 37 = ((45 : ℝ) / (128 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 37 = ((0, 32, -3), (-8, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 44 45 128 32 4 3 4 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_37
    (l0 := (((0 : ℝ) * p1 + (32 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((44 : Nat) : ℝ) / ((128 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((45 : Nat) : ℝ) / ((128 : Nat) : ℝ) = ((45 : ℝ) / (128 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_38 : checkLeafEd 45 46 128 32 4 3 4 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_38 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 38 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 38)
    (htri : InTri2D (leafEdges 38) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 38 = ((45 : ℝ) / (128 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 38 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 38 = ((0, 32, -3), (-8, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 45 46 128 32 4 3 4 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_38
    (l0 := (((0 : ℝ) * p1 + (32 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((45 : Nat) : ℝ) / ((128 : Nat) : ℝ) = ((45 : ℝ) / (128 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((46 : Nat) : ℝ) / ((128 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_39 : checkLeafEd 23 24 64 32 4 3 4 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_39 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 39 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 39)
    (htri : InTri2D (leafEdges 39) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 39 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 39 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 39 = ((0, 32, -3), (-8, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 64 32 4 3 4 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_39
    (l0 := (((0 : ℝ) * p1 + (32 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_40 : checkLeafEd 8 9 32 16 2 2 4 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_40 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 40 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 40)
    (htri : InTri2D (leafEdges 40) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 40 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 40 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 40 = ((0, 1, 0), (-4, -12, 1), (8, 8, -1)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 16 2 2 4 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_40
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-12 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_41 : checkLeafEd 9 10 32 16 2 2 4 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_41 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 41 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 41)
    (htri : InTri2D (leafEdges 41) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 41 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 41 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 41 = ((0, 1, 0), (-4, -12, 1), (8, 8, -1)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 32 16 2 2 4 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_41
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-12 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_42 : checkLeafEd 8 9 32 16 3 2 4 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_42 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 42 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 42)
    (htri : InTri2D (leafEdges 42) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 42 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 42 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 42 = ((4, 12, -1), (-4, -8, 1), (0, -16, 1)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 16 3 2 4 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_42
    (l0 := (((4 : ℝ) * p1 + (12 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_43 : checkLeafEd 9 10 32 16 3 2 4 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_43 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 43 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 43)
    (htri : InTri2D (leafEdges 43) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 43 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 43 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 43 = ((4, 12, -1), (-4, -8, 1), (0, -16, 1)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 32 16 3 2 4 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_43
    (l0 := (((4 : ℝ) * p1 + (12 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_44 : checkLeafEd 8 9 32 16 2 2 3 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_44 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 44 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 44)
    (htri : InTri2D (leafEdges 44) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 44 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 44 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 44 = ((0, 16, -1), (-4, -8, 1), (8, 8, -1)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 16 2 2 3 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_44
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_45 : checkLeafEd 9 10 32 16 2 2 3 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_45 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 45 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 45)
    (htri : InTri2D (leafEdges 45) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 45 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 45 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 45 = ((0, 16, -1), (-4, -8, 1), (8, 8, -1)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 32 16 2 2 3 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_45
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_46 : checkLeafEd 5 6 16 8 1 1 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_46 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 46 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 46)
    (htri : InTri2D (leafEdges 46) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 46 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 46 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 46 = ((0, 1, 0), (-4, -8, 1), (8, 8, -1)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 16 8 1 1 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_46
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_47 : checkLeafEd 8 9 32 8 2 1 2 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_47 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 47 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 47)
    (htri : InTri2D (leafEdges 47) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 47 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b2; norm_num] at hv_lo
  rw [show leafVHi 47 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b2; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 47 = ((4, 8, -1), (-4, -4, 1), (0, -8, 1)) by unfold leafEdges leafEdges_b2; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 8 2 1 2 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_47
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_02_neg {i : Nat} (hlo : 32 ≤ i) (hhi : i < 48)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 32 with
  | 0 =>
    have hi_eq : i = 32 := by omega
    subst hi_eq
    exact c1_leaf_neg_32 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 33 := by omega
    subst hi_eq
    exact c1_leaf_neg_33 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 34 := by omega
    subst hi_eq
    exact c1_leaf_neg_34 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 35 := by omega
    subst hi_eq
    exact c1_leaf_neg_35 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 36 := by omega
    subst hi_eq
    exact c1_leaf_neg_36 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 37 := by omega
    subst hi_eq
    exact c1_leaf_neg_37 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 38 := by omega
    subst hi_eq
    exact c1_leaf_neg_38 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 39 := by omega
    subst hi_eq
    exact c1_leaf_neg_39 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 40 := by omega
    subst hi_eq
    exact c1_leaf_neg_40 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 41 := by omega
    subst hi_eq
    exact c1_leaf_neg_41 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 42 := by omega
    subst hi_eq
    exact c1_leaf_neg_42 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 43 := by omega
    subst hi_eq
    exact c1_leaf_neg_43 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 44 := by omega
    subst hi_eq
    exact c1_leaf_neg_44 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 45 := by omega
    subst hi_eq
    exact c1_leaf_neg_45 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 46 := by omega
    subst hi_eq
    exact c1_leaf_neg_46 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 47 := by omega
    subst hi_eq
    exact c1_leaf_neg_47 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
