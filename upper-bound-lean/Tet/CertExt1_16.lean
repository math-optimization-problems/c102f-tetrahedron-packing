module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Tet

private theorem c1_chk_256 : checkLeafEd 11 12 16 4 3 3 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_256 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 256 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 256)
    (htri : InTri2D (leafEdges 256) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 256 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 256 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 256 = ((0, 2, -1), (-2, -4, 3), (4, 4, -3)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 11 12 16 4 3 3 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_256
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((12 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_257 : checkLeafEd 8 9 16 4 4 3 4 3 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_257 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 257 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 257)
    (htri : InTri2D (leafEdges 257) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 257 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 257 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 257 = ((2, 4, -3), (-1, -1, 1), (0, -4, 3)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 16 4 4 3 4 3 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_257
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_258 : checkLeafEd 9 10 16 4 4 3 4 3 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_258 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 258 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 258)
    (htri : InTri2D (leafEdges 258) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 258 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 258 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 258 = ((2, 4, -3), (-1, -1, 1), (0, -4, 3)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 4 4 3 4 3 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_258
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_259 : checkLeafEd 10 11 16 4 4 3 4 3 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_259 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 259 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 259)
    (htri : InTri2D (leafEdges 259) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 259 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 259 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 259 = ((2, 4, -3), (-1, -1, 1), (0, -4, 3)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 16 4 4 3 4 3 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_259
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_260 : checkLeafEd 11 12 16 4 4 3 4 3 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_260 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 260 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 260)
    (htri : InTri2D (leafEdges 260) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 260 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 260 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 260 = ((2, 4, -3), (-1, -1, 1), (0, -4, 3)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 11 12 16 4 4 3 4 3 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_260
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((12 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_261 : checkLeafEd 8 9 16 8 7 6 8 7 6 6 = true := by decide +kernel

private theorem c1_leaf_neg_261 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 261 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 261)
    (htri : InTri2D (leafEdges 261) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 261 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 261 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 261 = ((0, 4, -3), (-4, -8, 7), (1, 0, 0)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 16 8 7 6 8 7 6 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_261
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_262 : checkLeafEd 9 10 16 8 7 6 8 7 6 6 = true := by decide +kernel

private theorem c1_leaf_neg_262 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 262 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 262)
    (htri : InTri2D (leafEdges 262) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 262 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 262 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 262 = ((0, 4, -3), (-4, -8, 7), (1, 0, 0)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 8 7 6 8 7 6 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_262
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_263 : checkLeafEd 8 9 16 8 8 7 8 8 7 6 = true := by decide +kernel

private theorem c1_leaf_neg_263 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 263 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 263)
    (htri : InTri2D (leafEdges 263) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 263 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 263 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 263 = ((4, 8, -7), (-1, -1, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 16 8 8 7 8 8 7 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_263
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_264 : checkLeafEd 9 10 16 8 8 7 8 8 7 6 = true := by decide +kernel

private theorem c1_leaf_neg_264 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 264 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 264)
    (htri : InTri2D (leafEdges 264) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 264 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 264 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 264 = ((4, 8, -7), (-1, -1, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 8 8 7 8 8 7 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_264
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_265 : checkLeafEd 10 11 16 8 7 6 8 7 6 6 = true := by decide +kernel

private theorem c1_leaf_neg_265 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 265 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 265)
    (htri : InTri2D (leafEdges 265) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 265 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 265 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 265 = ((0, 4, -3), (-4, -8, 7), (1, 0, 0)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 16 8 7 6 8 7 6 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_265
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_266 : checkLeafEd 11 12 16 8 7 6 8 7 6 6 = true := by decide +kernel

private theorem c1_leaf_neg_266 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 266 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 266)
    (htri : InTri2D (leafEdges 266) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 266 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 266 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 266 = ((0, 4, -3), (-4, -8, 7), (1, 0, 0)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 11 12 16 8 7 6 8 7 6 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_266
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((12 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_267 : checkLeafEd 5 6 8 8 8 7 8 8 7 6 = true := by decide +kernel

private theorem c1_leaf_neg_267 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 267 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 267)
    (htri : InTri2D (leafEdges 267) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 267 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 267 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 267 = ((4, 8, -7), (-1, -1, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 8 8 8 7 8 8 7 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_267
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_268 : checkLeafEd 3 4 4 4 3 2 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_268 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 268 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 268)
    (htri : InTri2D (leafEdges 268) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 268 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 268 = (1 : ℝ) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 268 = ((0, 2, -1), (-2, -4, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 4 4 3 2 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_268
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_269 : checkLeafEd 3 4 4 4 4 3 4 3 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_269 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 269 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 269)
    (htri : InTri2D (leafEdges 269) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 269 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 269 = (1 : ℝ) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 269 = ((2, 4, -3), (-1, -1, 1), (0, -4, 3)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 4 4 4 3 4 3 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_269
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_270 : checkLeafEd 6 7 8 8 7 6 8 7 6 6 = true := by decide +kernel

private theorem c1_leaf_neg_270 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 270 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 270)
    (htri : InTri2D (leafEdges 270) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 270 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 270 = ((7 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 270 = ((0, 4, -3), (-4, -8, 7), (1, 0, 0)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 8 8 7 6 8 7 6 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_270
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((7 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_271 : checkLeafEd 6 7 8 8 8 7 8 8 7 6 = true := by decide +kernel

private theorem c1_leaf_neg_271 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 271 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 271)
    (htri : InTri2D (leafEdges 271) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 271 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b16; norm_num] at hv_lo
  rw [show leafVHi 271 = ((7 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b16; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 271 = ((4, 8, -7), (-1, -1, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b16; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 8 8 8 7 8 8 7 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_271
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((7 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_16_neg {i : Nat} (hlo : 256 ≤ i) (hhi : i < 272)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 256 with
  | 0 =>
    have hi_eq : i = 256 := by omega
    subst hi_eq
    exact c1_leaf_neg_256 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 257 := by omega
    subst hi_eq
    exact c1_leaf_neg_257 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 258 := by omega
    subst hi_eq
    exact c1_leaf_neg_258 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 259 := by omega
    subst hi_eq
    exact c1_leaf_neg_259 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 260 := by omega
    subst hi_eq
    exact c1_leaf_neg_260 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 261 := by omega
    subst hi_eq
    exact c1_leaf_neg_261 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 262 := by omega
    subst hi_eq
    exact c1_leaf_neg_262 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 263 := by omega
    subst hi_eq
    exact c1_leaf_neg_263 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 264 := by omega
    subst hi_eq
    exact c1_leaf_neg_264 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 265 := by omega
    subst hi_eq
    exact c1_leaf_neg_265 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 266 := by omega
    subst hi_eq
    exact c1_leaf_neg_266 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 267 := by omega
    subst hi_eq
    exact c1_leaf_neg_267 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 268 := by omega
    subst hi_eq
    exact c1_leaf_neg_268 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 269 := by omega
    subst hi_eq
    exact c1_leaf_neg_269 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 270 := by omega
    subst hi_eq
    exact c1_leaf_neg_270 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 271 := by omega
    subst hi_eq
    exact c1_leaf_neg_271 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
