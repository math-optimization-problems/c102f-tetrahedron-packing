module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt2M0

@[expose] public section

namespace Tet

private theorem c1_chk_224 : checkLeafEd 2 3 4 4 4 3 4 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_224 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 224 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 224)
    (htri : InTri2D (leafEdges 224) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 224 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 224 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 224 = ((0, 4, -1), (-1, -1, 1), (2, 0, -1)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 4 4 4 3 4 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_224
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((2 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_225 : checkLeafEd 3 4 4 4 4 2 3 1 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_225 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 225 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 225)
    (htri : InTri2D (leafEdges 225) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 225 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 225 = (1 : ℝ) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 225 = ((1, 2, -1), (0, 4, -1), (-2, -6, 3)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 4 4 4 2 3 1 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_225
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l2 := (((-2 : ℝ) * p1 + (-6 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_226 : checkLeafEd 3 4 4 8 8 6 8 1 2 0 = true := by decide +kernel

private theorem c1_leaf_neg_226 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 226 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 226)
    (htri : InTri2D (leafEdges 226) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 226 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 226 = (1 : ℝ) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 226 = ((1, 2, -1), (-1, -1, 1), (-4, -12, 5)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 4 8 8 6 8 1 2 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_226
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((-4 : ℝ) * p1 + (-12 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_227 : checkLeafEd 3 4 4 8 8 6 8 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_227 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 227 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 227)
    (htri : InTri2D (leafEdges 227) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 227 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 227 = (1 : ℝ) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 227 = ((4, 12, -5), (-1, -1, 1), (0, -4, 1)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 4 8 8 6 8 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_227
    (l0 := (((4 : ℝ) * p1 + (12 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_228 : checkLeafEd 3 4 4 4 4 2 4 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_228 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 228 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 228)
    (htri : InTri2D (leafEdges 228) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 228 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 228 = (1 : ℝ) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 228 = ((2, 6, -3), (-1, -1, 1), (0, -2, 1)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 4 4 4 2 4 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_228
    (l0 := (((2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_229 : checkLeafEd 16 17 32 16 9 8 9 9 8 8 = true := by decide +kernel

private theorem c1_leaf_neg_229 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 229 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 229)
    (htri : InTri2D (leafEdges 229) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 229 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 229 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 229 = ((0, 2, -1), (-16, -16, 9), (1, 0, 0)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 16 17 32 16 9 8 9 9 8 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_229
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((16 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((17 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_230 : checkLeafEd 17 18 32 32 17 16 18 17 16 16 = true := by decide +kernel

private theorem c1_leaf_neg_230 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 230 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 230)
    (htri : InTri2D (leafEdges 230) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 230 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 230 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 230 = ((0, 2, -1), (-16, -32, 17), (1, 0, 0)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 17 18 32 32 17 16 18 17 16 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_230
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (-32 : ℝ) * p2 + (17 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((17 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((18 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_231 : checkLeafEd 34 35 64 32 18 17 18 18 17 16 = true := by decide +kernel

private theorem c1_leaf_neg_231 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 231 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 231)
    (htri : InTri2D (leafEdges 231) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 231 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 231 = ((35 : ℝ) / (64 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 231 = ((16, 32, -17), (-16, -16, 9), (1, 0, 0)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 34 35 64 32 18 17 18 18 17 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_231
    (l0 := (((16 : ℝ) * p1 + (32 : ℝ) * p2 + (-17 : ℝ)) / (1 : ℝ)))
    (l1 := (((-16 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((34 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((35 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((35 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_232 : checkLeafEd 35 36 64 32 18 17 18 18 17 16 = true := by decide +kernel

private theorem c1_leaf_neg_232 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 232 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 232)
    (htri : InTri2D (leafEdges 232) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 232 = ((35 : ℝ) / (64 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 232 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 232 = ((16, 32, -17), (-16, -16, 9), (1, 0, 0)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 35 36 64 32 18 17 18 18 17 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_232
    (l0 := (((16 : ℝ) * p1 + (32 : ℝ) * p2 + (-17 : ℝ)) / (1 : ℝ)))
    (l1 := (((-16 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((35 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((35 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((36 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_233 : checkLeafEd 16 17 32 16 9 9 10 9 8 8 = true := by decide +kernel

private theorem c1_leaf_neg_233 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 233 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 233)
    (htri : InTri2D (leafEdges 233) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 233 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 233 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 233 = ((0, 2, -1), (-8, -16, 9), (16, 16, -9)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 16 17 32 16 9 9 10 9 8 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_233
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((16 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((17 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_234 : checkLeafEd 17 18 32 16 9 9 10 9 8 8 = true := by decide +kernel

private theorem c1_leaf_neg_234 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 234 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 234)
    (htri : InTri2D (leafEdges 234) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 234 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 234 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 234 = ((0, 2, -1), (-8, -16, 9), (16, 16, -9)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 17 18 32 16 9 9 10 9 8 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_234
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((17 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((18 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_235 : checkLeafEd 8 9 16 16 10 9 10 10 9 8 = true := by decide +kernel

private theorem c1_leaf_neg_235 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 235 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 235)
    (htri : InTri2D (leafEdges 235) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 235 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 235 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 235 = ((8, 16, -9), (-8, -8, 5), (1, 0, 0)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 16 16 10 9 10 10 9 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_235
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_236 : checkLeafEd 9 10 16 16 9 8 10 9 8 8 = true := by decide +kernel

private theorem c1_leaf_neg_236 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 236 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 236)
    (htri : InTri2D (leafEdges 236) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 236 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 236 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 236 = ((0, 2, -1), (-8, -16, 9), (1, 0, 0)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 16 9 8 10 9 8 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_236
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_237 : checkLeafEd 9 10 16 16 10 9 10 9 9 8 = true := by decide +kernel

private theorem c1_leaf_neg_237 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 237 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 237)
    (htri : InTri2D (leafEdges 237) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 237 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 237 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 237 = ((8, 16, -9), (-8, -8, 5), (0, -16, 9)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 16 10 9 10 9 9 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_237
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_238 : checkLeafEd 36 37 64 16 10 9 10 10 9 9 = true := by decide +kernel

private theorem c1_leaf_neg_238 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 238 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 238)
    (htri : InTri2D (leafEdges 238) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 238 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 238 = ((37 : ℝ) / (64 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 238 = ((0, 16, -9), (-8, -8, 5), (1, 0, 0)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 36 37 64 16 10 9 10 10 9 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_238
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((36 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((37 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((37 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_239 : checkLeafEd 37 38 64 16 10 9 10 10 9 9 = true := by decide +kernel

private theorem c1_leaf_neg_239 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 239 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 239)
    (htri : InTri2D (leafEdges 239) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 239 = ((37 : ℝ) / (64 : ℝ)) by unfold leafVLo leafVLo_b14; norm_num] at hv_lo
  rw [show leafVHi 239 = ((19 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b14; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 239 = ((0, 16, -9), (-8, -8, 5), (1, 0, 0)) by unfold leafEdges leafEdges_b14; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 37 38 64 16 10 9 10 10 9 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_239
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((37 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((37 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((38 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((19 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_14_neg {i : Nat} (hlo : 224 ≤ i) (hhi : i < 240)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 224 with
  | 0 =>
    have hi_eq : i = 224 := by omega
    subst hi_eq
    exact c1_leaf_neg_224 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 225 := by omega
    subst hi_eq
    exact c1_leaf_neg_225 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 226 := by omega
    subst hi_eq
    exact c1_leaf_neg_226 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 227 := by omega
    subst hi_eq
    exact c1_leaf_neg_227 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 228 := by omega
    subst hi_eq
    exact c1_leaf_neg_228 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 229 := by omega
    subst hi_eq
    exact c1_leaf_neg_229 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 230 := by omega
    subst hi_eq
    exact c1_leaf_neg_230 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 231 := by omega
    subst hi_eq
    exact c1_leaf_neg_231 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 232 := by omega
    subst hi_eq
    exact c1_leaf_neg_232 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 233 := by omega
    subst hi_eq
    exact c1_leaf_neg_233 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 234 := by omega
    subst hi_eq
    exact c1_leaf_neg_234 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 235 := by omega
    subst hi_eq
    exact c1_leaf_neg_235 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 236 := by omega
    subst hi_eq
    exact c1_leaf_neg_236 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 237 := by omega
    subst hi_eq
    exact c1_leaf_neg_237 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 238 := by omega
    subst hi_eq
    exact c1_leaf_neg_238 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 239 := by omega
    subst hi_eq
    exact c1_leaf_neg_239 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
