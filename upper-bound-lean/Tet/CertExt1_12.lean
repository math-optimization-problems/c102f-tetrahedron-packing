module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_07

@[expose] public section

namespace Tet

private theorem c1_chk_192 : checkLeafEd 23 24 32 32 30 30 31 2 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_192 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 192 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 192)
    (htri : InTri2D (leafEdges 192) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 192 = ((23 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 192 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 192 = ((-16, 0, 15), (-1, -2, 1), (16, 16, -15)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 32 32 30 30 31 2 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_192
    (l0 := (((-16 : ℝ) * p1 + (0 : ℝ) * p2 + (15 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (16 : ℝ) * p2 + (-15 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((23 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_193 : checkLeafEd 5 6 8 16 14 14 15 2 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_193 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 193 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 193)
    (htri : InTri2D (leafEdges 193) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 193 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 193 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 193 = ((-8, 0, 7), (-1, -2, 1), (8, 8, -7)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 8 16 14 14 15 2 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_193
    (l0 := (((-8 : ℝ) * p1 + (0 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_194 : checkLeafEd 5 6 8 8 6 6 7 2 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_194 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 194 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 194)
    (htri : InTri2D (leafEdges 194) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 194 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 194 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 194 = ((-4, 0, 3), (-1, -2, 1), (4, 4, -3)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 8 8 6 6 7 2 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_194
    (l0 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_195 : checkLeafEd 2 3 4 4 2 2 3 1 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_195 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 195 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 195)
    (htri : InTri2D (leafEdges 195) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 195 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 195 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 195 = ((-2, 0, 1), (0, -4, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 4 4 2 2 3 1 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_195
    (l0 := (((-2 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_196 : checkLeafEd 4 5 8 8 5 4 6 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_196 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 196 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 196)
    (htri : InTri2D (leafEdges 196) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 196 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 196 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 196 = ((0, 4, -1), (-1, -2, 1), (4, 0, -1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 8 5 4 6 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_196
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_197 : checkLeafEd 4 5 8 8 4 4 5 3 2 3 = true := by decide +kernel

private theorem c1_leaf_neg_197 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 197 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 197)
    (htri : InTri2D (leafEdges 197) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 197 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 197 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 197 = ((-4, 0, 1), (0, -8, 3), (2, 2, -1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 8 4 4 5 3 2 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_197
    (l0 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_198 : checkLeafEd 16 17 32 8 4 4 5 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_198 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 198 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 198)
    (htri : InTri2D (leafEdges 198) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 198 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 198 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 198 = ((0, 8, -3), (-1, -2, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 16 17 32 8 4 4 5 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_198
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((16 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((17 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_199 : checkLeafEd 17 18 32 8 4 4 5 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_199 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 199 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 199)
    (htri : InTri2D (leafEdges 199) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 199 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 199 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 199 = ((0, 8, -3), (-1, -2, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 17 18 32 8 4 4 5 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_199
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((17 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((18 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_200 : checkLeafEd 9 10 16 8 4 4 5 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_200 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 200 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 200)
    (htri : InTri2D (leafEdges 200) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 200 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 200 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 200 = ((0, 8, -3), (-1, -2, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 8 4 4 5 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_200
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_201 : checkLeafEd 5 6 8 4 2 2 3 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_201 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 201 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 201)
    (htri : InTri2D (leafEdges 201) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 201 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 201 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 201 = ((0, 4, -1), (-1, -2, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 8 4 2 2 3 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_201
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_202 : checkLeafEd 3 4 4 4 3 2 4 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_202 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 202 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 202)
    (htri : InTri2D (leafEdges 202) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 202 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 202 = (1 : ℝ) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 202 = ((0, 1, 0), (-1, -2, 1), (2, 0, -1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 4 4 3 2 4 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_202
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_203 : checkLeafEd 3 4 4 4 2 2 3 2 0 1 = true := by decide +kernel

private theorem c1_leaf_neg_203 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 203 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 203)
    (htri : InTri2D (leafEdges 203) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 203 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 203 = (1 : ℝ) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 203 = ((-2, 0, 1), (-1, -2, 1), (2, 2, -1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 4 4 2 2 3 2 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_203
    (l0 := (((-2 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_204 : checkLeafEd 16 17 32 8 5 4 5 4 4 3 = true := by decide +kernel

private theorem c1_leaf_neg_204 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 204 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 204)
    (htri : InTri2D (leafEdges 204) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 204 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 204 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 204 = ((1, 2, -1), (-8, -8, 5), (0, -2, 1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 16 17 32 8 5 4 5 4 4 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_204
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((16 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((17 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_205 : checkLeafEd 17 18 32 8 5 4 5 4 4 3 = true := by decide +kernel

private theorem c1_leaf_neg_205 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 205 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 205)
    (htri : InTri2D (leafEdges 205) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 205 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 205 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 205 = ((1, 2, -1), (-8, -8, 5), (0, -2, 1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 17 18 32 8 5 4 5 4 4 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_205
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((17 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((18 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_206 : checkLeafEd 9 10 16 8 5 4 5 4 4 3 = true := by decide +kernel

private theorem c1_leaf_neg_206 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 206 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 206)
    (htri : InTri2D (leafEdges 206) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 206 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 206 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 206 = ((1, 2, -1), (-8, -8, 5), (0, -2, 1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 8 5 4 5 4 4 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_206
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_207 : checkLeafEd 4 5 8 8 6 5 5 4 4 3 = true := by decide +kernel

private theorem c1_leaf_neg_207 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 207 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 207)
    (htri : InTri2D (leafEdges 207) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 207 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b12; norm_num] at hv_lo
  rw [show leafVHi 207 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b12; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 207 = ((8, 8, -5), (-4, 0, 1), (0, -2, 1)) by unfold leafEdges leafEdges_b12; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 8 6 5 5 4 4 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_207
    (l0 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_12_neg {i : Nat} (hlo : 192 ≤ i) (hhi : i < 208)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 192 with
  | 0 =>
    have hi_eq : i = 192 := by omega
    subst hi_eq
    exact c1_leaf_neg_192 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 193 := by omega
    subst hi_eq
    exact c1_leaf_neg_193 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 194 := by omega
    subst hi_eq
    exact c1_leaf_neg_194 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 195 := by omega
    subst hi_eq
    exact c1_leaf_neg_195 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 196 := by omega
    subst hi_eq
    exact c1_leaf_neg_196 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 197 := by omega
    subst hi_eq
    exact c1_leaf_neg_197 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 198 := by omega
    subst hi_eq
    exact c1_leaf_neg_198 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 199 := by omega
    subst hi_eq
    exact c1_leaf_neg_199 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 200 := by omega
    subst hi_eq
    exact c1_leaf_neg_200 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 201 := by omega
    subst hi_eq
    exact c1_leaf_neg_201 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 202 := by omega
    subst hi_eq
    exact c1_leaf_neg_202 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 203 := by omega
    subst hi_eq
    exact c1_leaf_neg_203 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 204 := by omega
    subst hi_eq
    exact c1_leaf_neg_204 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 205 := by omega
    subst hi_eq
    exact c1_leaf_neg_205 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 206 := by omega
    subst hi_eq
    exact c1_leaf_neg_206 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 207 := by omega
    subst hi_eq
    exact c1_leaf_neg_207 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
