module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_05

@[expose] public section

namespace Tet

private theorem c1_chk_0 : checkLeafEd 0 1 8 4 1 0 1 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_0 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 0 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 0)
    (htri : InTri2D (leafEdges 0) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 0 = (0 : ℝ) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 0 = ((1 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 0 = ((0, 1, 0), (-4, -4, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 8 4 1 0 1 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_0
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((8 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_1 : checkLeafEd 2 3 16 16 1 0 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_1 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 1 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 1)
    (htri : InTri2D (leafEdges 1) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 1 = ((1 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 1 = ((3 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 1 = ((0, 1, 0), (-8, -16, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 16 16 1 0 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_1
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_2 : checkLeafEd 2 3 16 16 2 1 2 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_2 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 2 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 2)
    (htri : InTri2D (leafEdges 2) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 2 = ((1 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 2 = ((3 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 2 = ((8, 16, -1), (-8, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 16 16 2 1 2 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_2
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_3 : checkLeafEd 6 7 32 32 1 0 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_3 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 3 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 3)
    (htri : InTri2D (leafEdges 3) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 3 = ((3 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 3 = ((7 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 3 = ((0, 1, 0), (-16, -32, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 32 32 1 0 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_3
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (-32 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((3 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((7 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_4 : checkLeafEd 7 8 32 32 1 0 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_4 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 4 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 4)
    (htri : InTri2D (leafEdges 4) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 4 = ((7 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 4 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 4 = ((0, 1, 0), (-16, -32, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 32 32 1 0 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_4
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (-32 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((7 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_5 : checkLeafEd 3 4 16 32 2 1 2 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_5 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 5 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 5)
    (htri : InTri2D (leafEdges 5) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 5 = ((3 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 5 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 5 = ((16, 32, -1), (-16, -16, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 16 32 2 1 2 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_5
    (l0 := (((16 : ℝ) * p1 + (32 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-16 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_6 : checkLeafEd 3 4 16 16 1 1 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_6 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 6 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 6)
    (htri : InTri2D (leafEdges 6) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 6 = ((3 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 6 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 6 = ((0, 1, 0), (-8, -16, 1), (16, 16, -1)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 16 16 1 1 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_6
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_7 : checkLeafEd 3 4 16 16 2 1 2 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_7 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 7 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 7)
    (htri : InTri2D (leafEdges 7) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 7 = ((3 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 7 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 7 = ((8, 16, -1), (-8, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 16 16 2 1 2 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_7
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_8 : checkLeafEd 1 2 8 8 1 1 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_8 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 8 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 8)
    (htri : InTri2D (leafEdges 8) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 8 = ((1 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 8 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 8 = ((0, 1, 0), (-4, -8, 1), (8, 8, -1)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 1 2 8 8 1 1 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_8
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((1 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_9 : checkLeafEd 1 2 8 8 2 1 2 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_9 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 9 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 9)
    (htri : InTri2D (leafEdges 9) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 9 = ((1 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 9 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 9 = ((4, 8, -1), (-4, -4, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 1 2 8 8 2 1 2 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_9
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((1 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_10 : checkLeafEd 0 1 8 4 1 1 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_10 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 10 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 10)
    (htri : InTri2D (leafEdges 10) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 10 = (0 : ℝ) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 10 = ((1 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 10 = ((0, 1, 0), (-2, -4, 1), (4, 4, -1)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 8 4 1 1 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_10
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((8 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_11 : checkLeafEd 2 3 16 8 2 2 3 2 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_11 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 11 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 11)
    (htri : InTri2D (leafEdges 11) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 11 = ((1 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 11 = ((3 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 11 = ((0, 1, 0), (-8, -12, 3), (4, 4, -1)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 16 8 2 2 3 2 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_11
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-12 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_12 : checkLeafEd 3 4 16 8 2 2 3 2 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_12 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 12 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 12)
    (htri : InTri2D (leafEdges 12) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 12 = ((3 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 12 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 12 = ((0, 1, 0), (-8, -12, 3), (4, 4, -1)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 16 8 2 2 3 2 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_12
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-12 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_13 : checkLeafEd 1 2 8 8 2 3 4 2 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_13 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 13 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 13)
    (htri : InTri2D (leafEdges 13) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 13 = ((1 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 13 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 13 = ((0, 1, 0), (-2, -4, 1), (8, 12, -3)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 1 2 8 8 2 3 4 2 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_13
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((1 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_14 : checkLeafEd 0 1 4 8 4 2 4 1 2 0 = true := by decide +kernel

private theorem c1_leaf_neg_14 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 14 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 14)
    (htri : InTri2D (leafEdges 14) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 14 = (0 : ℝ) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 14 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 14 = ((2, 4, -1), (-2, -2, 1), (-4, -12, 3)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 4 8 4 2 4 1 2 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_14
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((-4 : ℝ) * p1 + (-12 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_15 : checkLeafEd 0 1 8 8 4 2 4 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_15 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 15 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 15)
    (htri : InTri2D (leafEdges 15) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 15 = (0 : ℝ) by unfold leafVLo leafVLo_b0; norm_num] at hv_lo
  rw [show leafVHi 15 = ((1 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b0; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 15 = ((4, 12, -3), (-2, -2, 1), (0, -4, 1)) by unfold leafEdges leafEdges_b0; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 8 8 4 2 4 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_15
    (l0 := (((4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((8 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_00_neg {i : Nat} (hlo : 0 ≤ i) (hhi : i < 16)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 0 with
  | 0 =>
    have hi_eq : i = 0 := by omega
    subst hi_eq
    exact c1_leaf_neg_0 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 1 := by omega
    subst hi_eq
    exact c1_leaf_neg_1 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 2 := by omega
    subst hi_eq
    exact c1_leaf_neg_2 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 3 := by omega
    subst hi_eq
    exact c1_leaf_neg_3 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 4 := by omega
    subst hi_eq
    exact c1_leaf_neg_4 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 5 := by omega
    subst hi_eq
    exact c1_leaf_neg_5 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 6 := by omega
    subst hi_eq
    exact c1_leaf_neg_6 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 7 := by omega
    subst hi_eq
    exact c1_leaf_neg_7 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 8 := by omega
    subst hi_eq
    exact c1_leaf_neg_8 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 9 := by omega
    subst hi_eq
    exact c1_leaf_neg_9 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 10 := by omega
    subst hi_eq
    exact c1_leaf_neg_10 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 11 := by omega
    subst hi_eq
    exact c1_leaf_neg_11 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 12 := by omega
    subst hi_eq
    exact c1_leaf_neg_12 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 13 := by omega
    subst hi_eq
    exact c1_leaf_neg_13 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 14 := by omega
    subst hi_eq
    exact c1_leaf_neg_14 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 15 := by omega
    subst hi_eq
    exact c1_leaf_neg_15 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
