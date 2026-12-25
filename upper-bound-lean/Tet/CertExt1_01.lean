module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_09

@[expose] public section

namespace Tet

private theorem c1_chk_16 : checkLeafEd 1 2 8 8 4 2 4 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_16 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 16 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 16)
    (htri : InTri2D (leafEdges 16) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 16 = ((1 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 16 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 16 = ((4, 12, -3), (-2, -2, 1), (0, -4, 1)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 1 2 8 8 4 2 4 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_16
    (l0 := (((4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((1 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_17 : checkLeafEd 0 1 4 4 2 1 2 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_17 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 17 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 17)
    (htri : InTri2D (leafEdges 17) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 17 = (0 : ℝ) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 17 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 17 = ((0, 4, -1), (-2, -2, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 4 4 2 1 2 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_17
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_18 : checkLeafEd 8 9 32 32 2 0 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_18 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 18 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 18)
    (htri : InTri2D (leafEdges 18) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 18 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 18 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 18 = ((0, 1, 0), (-16, -16, 1), (1, -1, 0)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 32 2 0 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_18
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (-1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_19 : checkLeafEd 8 9 32 32 4 2 2 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_19 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 19 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 19)
    (htri : InTri2D (leafEdges 19) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 19 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 19 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 19 = ((16, 16, -1), (-16, 0, 1), (1, -1, 0)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 32 4 2 2 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_19
    (l0 := (((16 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-16 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (-1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_20 : checkLeafEd 9 10 32 16 2 0 1 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_20 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 20 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 20)
    (htri : InTri2D (leafEdges 20) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 20 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 20 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 20 = ((0, 1, 0), (-16, 0, 1), (1, -1, 0)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 32 16 2 0 1 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_20
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (-1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_21 : checkLeafEd 8 9 32 16 2 1 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_21 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 21 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 21)
    (htri : InTri2D (leafEdges 21) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 21 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 21 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 21 = ((0, 1, 0), (-8, -8, 1), (16, 0, -1)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 16 2 1 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_21
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_22 : checkLeafEd 9 10 32 16 2 1 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_22 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 22 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 22)
    (htri : InTri2D (leafEdges 22) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 22 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 22 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 22 = ((0, 1, 0), (-8, -8, 1), (16, 0, -1)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 32 16 2 1 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_22
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_23 : checkLeafEd 8 9 32 64 2 0 2 2 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_23 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 23 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 23)
    (htri : InTri2D (leafEdges 23) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 23 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 23 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 23 = ((-1, 1, 0), (-32, -32, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 64 2 0 2 2 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_23
    (l0 := (((-1 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((-32 : ℝ) * p1 + (-32 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (64 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_24 : checkLeafEd 8 9 32 64 2 2 4 2 1 2 = true := by decide +kernel

private theorem c1_leaf_neg_24 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 24 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 24)
    (htri : InTri2D (leafEdges 24) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 24 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 24 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 24 = ((-1, 1, 0), (0, -32, 1), (32, 32, -1)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 64 2 2 4 2 1 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_24
    (l0 := (((-1 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (-32 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((32 : ℝ) * p1 + (32 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_25 : checkLeafEd 8 9 32 32 1 2 4 1 1 2 = true := by decide +kernel

private theorem c1_leaf_neg_25 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 25 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 25)
    (htri : InTri2D (leafEdges 25) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 25 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 25 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 25 = ((-1, 1, 0), (16, -32, 1), (0, 32, -1)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 32 1 2 4 1 1 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_25
    (l0 := (((-1 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((16 : ℝ) * p1 + (-32 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (32 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_26 : checkLeafEd 8 9 32 32 2 1 4 2 1 2 = true := by decide +kernel

private theorem c1_leaf_neg_26 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 26 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 26)
    (htri : InTri2D (leafEdges 26) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 26 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 26 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 26 = ((-16, 32, -1), (0, -16, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 32 2 1 4 2 1 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_26
    (l0 := (((-16 : ℝ) * p1 + (32 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_27 : checkLeafEd 9 10 32 16 1 0 2 1 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_27 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 27 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 27)
    (htri : InTri2D (leafEdges 27) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 27 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 27 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 27 = ((-1, 1, 0), (0, -16, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 32 16 1 0 2 1 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_27
    (l0 := (((-1 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_28 : checkLeafEd 8 9 32 16 2 1 2 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_28 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 28 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 28)
    (htri : InTri2D (leafEdges 28) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 28 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 28 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 28 = ((0, 16, -1), (-8, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 32 16 2 1 2 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_28
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_29 : checkLeafEd 9 10 32 16 2 1 2 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_29 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 29 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 29)
    (htri : InTri2D (leafEdges 29) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 29 = ((9 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 29 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 29 = ((0, 16, -1), (-8, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 32 16 2 1 2 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_29
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_30 : checkLeafEd 5 6 16 16 1 0 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_30 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 30 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 30)
    (htri : InTri2D (leafEdges 30) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 30 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 30 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 30 = ((0, 1, 0), (-8, -16, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 16 16 1 0 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_30
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_31 : checkLeafEd 5 6 16 16 2 1 2 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_31 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 31 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 31)
    (htri : InTri2D (leafEdges 31) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 31 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b1; norm_num] at hv_lo
  rw [show leafVHi 31 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b1; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 31 = ((8, 16, -1), (-8, -8, 1), (0, -16, 1)) by unfold leafEdges leafEdges_b1; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 16 16 2 1 2 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_31
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_01_neg {i : Nat} (hlo : 16 ≤ i) (hhi : i < 32)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 16 with
  | 0 =>
    have hi_eq : i = 16 := by omega
    subst hi_eq
    exact c1_leaf_neg_16 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 17 := by omega
    subst hi_eq
    exact c1_leaf_neg_17 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 18 := by omega
    subst hi_eq
    exact c1_leaf_neg_18 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 19 := by omega
    subst hi_eq
    exact c1_leaf_neg_19 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 20 := by omega
    subst hi_eq
    exact c1_leaf_neg_20 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 21 := by omega
    subst hi_eq
    exact c1_leaf_neg_21 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 22 := by omega
    subst hi_eq
    exact c1_leaf_neg_22 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 23 := by omega
    subst hi_eq
    exact c1_leaf_neg_23 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 24 := by omega
    subst hi_eq
    exact c1_leaf_neg_24 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 25 := by omega
    subst hi_eq
    exact c1_leaf_neg_25 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 26 := by omega
    subst hi_eq
    exact c1_leaf_neg_26 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 27 := by omega
    subst hi_eq
    exact c1_leaf_neg_27 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 28 := by omega
    subst hi_eq
    exact c1_leaf_neg_28 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 29 := by omega
    subst hi_eq
    exact c1_leaf_neg_29 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 30 := by omega
    subst hi_eq
    exact c1_leaf_neg_30 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 31 := by omega
    subst hi_eq
    exact c1_leaf_neg_31 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
