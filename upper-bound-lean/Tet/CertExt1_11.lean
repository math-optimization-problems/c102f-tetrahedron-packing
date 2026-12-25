module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_03

@[expose] public section

namespace Tet

private theorem c1_chk_176 : checkLeafEd 3 4 4 4 2 1 2 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_176 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 176 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 176)
    (htri : InTri2D (leafEdges 176) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 176 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 176 = (1 : ℝ) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 176 = ((2, 4, -1), (-2, -2, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 4 4 2 1 2 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_176
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_177 : checkLeafEd 16 17 32 8 5 4 5 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_177 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 177 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 177)
    (htri : InTri2D (leafEdges 177) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 177 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 177 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 177 = ((0, 1, 0), (-8, -8, 5), (2, 0, -1)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 16 17 32 8 5 4 5 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_177
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((16 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((17 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_178 : checkLeafEd 17 18 32 8 5 4 5 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_178 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 178 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 178)
    (htri : InTri2D (leafEdges 178) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 178 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 178 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 178 = ((0, 1, 0), (-8, -8, 5), (2, 0, -1)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 17 18 32 8 5 4 5 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_178
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((17 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((18 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_179 : checkLeafEd 9 10 16 8 5 4 5 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_179 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 179 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 179)
    (htri : InTri2D (leafEdges 179) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 179 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 179 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 179 = ((0, 1, 0), (-8, -8, 5), (2, 0, -1)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 8 5 4 5 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_179
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_180 : checkLeafEd 8 9 16 8 6 5 5 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_180 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 180 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 180)
    (htri : InTri2D (leafEdges 180) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 180 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 180 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 180 = ((8, 8, -5), (-8, -4, 5), (2, 0, -1)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 16 8 6 5 5 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_180
    (l0 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-4 : ℝ) * p2 + (5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_181 : checkLeafEd 9 10 16 8 6 5 5 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_181 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 181 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 181)
    (htri : InTri2D (leafEdges 181) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 181 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 181 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 181 = ((8, 8, -5), (-8, -4, 5), (2, 0, -1)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 8 6 5 5 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_181
    (l0 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-4 : ℝ) * p2 + (5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_182 : checkLeafEd 8 9 16 8 6 5 6 2 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_182 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 182 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 182)
    (htri : InTri2D (leafEdges 182) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 182 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 182 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 182 = ((0, 1, 0), (-4, -4, 3), (8, 4, -5)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 16 8 6 5 6 2 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_182
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_183 : checkLeafEd 9 10 16 8 6 5 6 2 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_183 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 183 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 183)
    (htri : InTri2D (leafEdges 183) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 183 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 183 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 183 = ((0, 1, 0), (-4, -4, 3), (8, 4, -5)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 8 6 5 6 2 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_183
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_184 : checkLeafEd 5 6 8 4 3 2 3 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_184 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 184 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 184)
    (htri : InTri2D (leafEdges 184) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 184 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 184 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 184 = ((0, 1, 0), (-4, -4, 3), (2, 0, -1)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 8 4 3 2 3 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_184
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_185 : checkLeafEd 4 5 8 8 7 6 8 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_185 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 185 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 185)
    (htri : InTri2D (leafEdges 185) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 185 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 185 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 185 = ((0, 1, 0), (-1, -2, 1), (4, 0, -3)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 8 7 6 8 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_185
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_186 : checkLeafEd 4 5 8 8 6 6 7 2 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_186 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 186 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 186)
    (htri : InTri2D (leafEdges 186) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 186 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 186 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 186 = ((-4, 0, 3), (-1, -2, 1), (4, 4, -3)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 8 6 6 7 2 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_186
    (l0 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_187 : checkLeafEd 5 6 8 8 7 6 7 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_187 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 187 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 187)
    (htri : InTri2D (leafEdges 187) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 187 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 187 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 187 = ((0, 1, 0), (-8, -8, 7), (4, 0, -3)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 8 8 7 6 7 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_187
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_188 : checkLeafEd 10 11 16 16 15 14 16 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_188 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 188 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 188)
    (htri : InTri2D (leafEdges 188) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 188 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 188 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 188 = ((0, 1, 0), (-1, -2, 1), (8, 0, -7)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 16 16 15 14 16 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_188
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (0 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_189 : checkLeafEd 11 12 16 16 15 14 15 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_189 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 189 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 189)
    (htri : InTri2D (leafEdges 189) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 189 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 189 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 189 = ((0, 1, 0), (-16, -16, 15), (8, 0, -7)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 11 12 16 16 15 14 15 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_189
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (-16 : ℝ) * p2 + (15 : ℝ)) / (1 : ℝ)))
    (l2 := (((8 : ℝ) * p1 + (0 : ℝ) * p2 + (-7 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((12 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_190 : checkLeafEd 22 23 32 16 15 15 16 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_190 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 190 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 190)
    (htri : InTri2D (leafEdges 190) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 190 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 190 = ((23 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 190 = ((0, 1, 0), (-1, -2, 1), (16, 16, -15)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 22 23 32 16 15 15 16 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_190
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (16 : ℝ) * p2 + (-15 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((22 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((23 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((23 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_191 : checkLeafEd 23 24 32 32 31 30 32 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_191 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 191 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 191)
    (htri : InTri2D (leafEdges 191) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 191 = ((23 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b11; norm_num] at hv_lo
  rw [show leafVHi 191 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b11; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 191 = ((0, 1, 0), (-1, -2, 1), (16, 0, -15)) by unfold leafEdges leafEdges_b11; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 32 32 31 30 32 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_191
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (0 : ℝ) * p2 + (-15 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((23 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_11_neg {i : Nat} (hlo : 176 ≤ i) (hhi : i < 192)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 176 with
  | 0 =>
    have hi_eq : i = 176 := by omega
    subst hi_eq
    exact c1_leaf_neg_176 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 177 := by omega
    subst hi_eq
    exact c1_leaf_neg_177 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 178 := by omega
    subst hi_eq
    exact c1_leaf_neg_178 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 179 := by omega
    subst hi_eq
    exact c1_leaf_neg_179 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 180 := by omega
    subst hi_eq
    exact c1_leaf_neg_180 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 181 := by omega
    subst hi_eq
    exact c1_leaf_neg_181 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 182 := by omega
    subst hi_eq
    exact c1_leaf_neg_182 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 183 := by omega
    subst hi_eq
    exact c1_leaf_neg_183 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 184 := by omega
    subst hi_eq
    exact c1_leaf_neg_184 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 185 := by omega
    subst hi_eq
    exact c1_leaf_neg_185 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 186 := by omega
    subst hi_eq
    exact c1_leaf_neg_186 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 187 := by omega
    subst hi_eq
    exact c1_leaf_neg_187 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 188 := by omega
    subst hi_eq
    exact c1_leaf_neg_188 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 189 := by omega
    subst hi_eq
    exact c1_leaf_neg_189 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 190 := by omega
    subst hi_eq
    exact c1_leaf_neg_190 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 191 := by omega
    subst hi_eq
    exact c1_leaf_neg_191 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
