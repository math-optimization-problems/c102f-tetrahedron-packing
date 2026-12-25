module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_16

@[expose] public section

namespace Tet

private theorem c1_chk_240 : checkLeafEd 19 20 32 16 10 9 10 10 9 9 = true := by decide +kernel

private theorem c1_leaf_neg_240 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 240 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 240)
    (htri : InTri2D (leafEdges 240) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 240 = ((19 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 240 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 240 = ((0, 16, -9), (-8, -8, 5), (1, 0, 0)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 19 20 32 16 10 9 10 10 9 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_240
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((19 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((19 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((20 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_241 : checkLeafEd 8 9 16 8 5 5 6 5 4 4 = true := by decide +kernel

private theorem c1_leaf_neg_241 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 241 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 241)
    (htri : InTri2D (leafEdges 241) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 241 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 241 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 241 = ((0, 2, -1), (-4, -8, 5), (8, 8, -5)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 16 8 5 5 6 5 4 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_241
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_242 : checkLeafEd 18 19 32 8 5 5 6 5 4 4 = true := by decide +kernel

private theorem c1_leaf_neg_242 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 242 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 242)
    (htri : InTri2D (leafEdges 242) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 242 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 242 = ((19 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 242 = ((0, 2, -1), (-4, -8, 5), (8, 8, -5)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 18 19 32 8 5 5 6 5 4 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_242
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((18 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((19 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((19 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_243 : checkLeafEd 19 20 32 8 5 5 6 5 4 4 = true := by decide +kernel

private theorem c1_leaf_neg_243 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 243 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 243)
    (htri : InTri2D (leafEdges 243) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 243 = ((19 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 243 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 243 = ((0, 2, -1), (-4, -8, 5), (8, 8, -5)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 19 20 32 8 5 5 6 5 4 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_243
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((19 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((19 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((20 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_244 : checkLeafEd 8 9 16 8 6 5 6 5 5 4 = true := by decide +kernel

private theorem c1_leaf_neg_244 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 244 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 244)
    (htri : InTri2D (leafEdges 244) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 244 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 244 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 244 = ((4, 8, -5), (-4, -4, 3), (0, -8, 5)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 16 8 6 5 6 5 5 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_244
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_245 : checkLeafEd 18 19 32 8 6 5 6 5 5 4 = true := by decide +kernel

private theorem c1_leaf_neg_245 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 245 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 245)
    (htri : InTri2D (leafEdges 245) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 245 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 245 = ((19 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 245 = ((4, 8, -5), (-4, -4, 3), (0, -8, 5)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 18 19 32 8 6 5 6 5 5 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_245
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((18 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((19 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((19 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_246 : checkLeafEd 19 20 32 8 6 5 6 5 5 4 = true := by decide +kernel

private theorem c1_leaf_neg_246 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 246 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 246)
    (htri : InTri2D (leafEdges 246) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 246 = ((19 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 246 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 246 = ((4, 8, -5), (-4, -4, 3), (0, -8, 5)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 19 20 32 8 6 5 6 5 5 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_246
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((19 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((19 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((20 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_247 : checkLeafEd 8 9 16 8 6 5 6 6 5 5 = true := by decide +kernel

private theorem c1_leaf_neg_247 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 247 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 247)
    (htri : InTri2D (leafEdges 247) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 247 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 247 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 247 = ((0, 8, -5), (-4, -4, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 16 8 6 5 6 6 5 5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_247
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_248 : checkLeafEd 18 19 32 16 11 10 12 11 10 10 = true := by decide +kernel

private theorem c1_leaf_neg_248 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 248 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 248)
    (htri : InTri2D (leafEdges 248) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 248 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 248 = ((19 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 248 = ((0, 8, -5), (-8, -16, 11), (1, 0, 0)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 18 19 32 16 11 10 12 11 10 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_248
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (11 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((18 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((19 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((19 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_249 : checkLeafEd 19 20 32 16 11 10 12 11 10 10 = true := by decide +kernel

private theorem c1_leaf_neg_249 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 249 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 249)
    (htri : InTri2D (leafEdges 249) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 249 = ((19 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 249 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 249 = ((0, 8, -5), (-8, -16, 11), (1, 0, 0)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 19 20 32 16 11 10 12 11 10 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_249
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (11 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((19 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((19 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((20 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_250 : checkLeafEd 9 10 16 16 12 11 12 12 11 10 = true := by decide +kernel

private theorem c1_leaf_neg_250 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 250 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 250)
    (htri : InTri2D (leafEdges 250) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 250 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 250 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 250 = ((8, 16, -11), (-4, -4, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 16 12 11 12 12 11 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_250
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-11 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_251 : checkLeafEd 5 6 8 8 5 4 6 5 4 4 = true := by decide +kernel

private theorem c1_leaf_neg_251 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 251 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 251)
    (htri : InTri2D (leafEdges 251) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 251 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 251 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 251 = ((0, 2, -1), (-4, -8, 5), (1, 0, 0)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 8 8 5 4 6 5 4 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_251
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (5 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_252 : checkLeafEd 10 11 16 8 6 5 6 6 5 4 = true := by decide +kernel

private theorem c1_leaf_neg_252 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 252 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 252)
    (htri : InTri2D (leafEdges 252) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 252 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 252 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 252 = ((4, 8, -5), (-4, -4, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 16 8 6 5 6 6 5 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_252
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_253 : checkLeafEd 11 12 16 8 6 5 6 6 5 4 = true := by decide +kernel

private theorem c1_leaf_neg_253 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 253 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 253)
    (htri : InTri2D (leafEdges 253) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 253 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 253 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 253 = ((4, 8, -5), (-4, -4, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 11 12 16 8 6 5 6 6 5 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_253
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((12 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_254 : checkLeafEd 4 5 8 4 3 3 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_254 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 254 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 254)
    (htri : InTri2D (leafEdges 254) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 254 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 254 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 254 = ((0, 2, -1), (-2, -4, 3), (4, 4, -3)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 4 3 3 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_254
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_255 : checkLeafEd 10 11 16 4 3 3 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_255 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 255 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 255)
    (htri : InTri2D (leafEdges 255) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 255 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b15; norm_num] at hv_lo
  rw [show leafVHi 255 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b15; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 255 = ((0, 2, -1), (-2, -4, 3), (4, 4, -3)) by unfold leafEdges leafEdges_b15; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 16 4 3 3 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_255
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_15_neg {i : Nat} (hlo : 240 ≤ i) (hhi : i < 256)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 240 with
  | 0 =>
    have hi_eq : i = 240 := by omega
    subst hi_eq
    exact c1_leaf_neg_240 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 241 := by omega
    subst hi_eq
    exact c1_leaf_neg_241 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 242 := by omega
    subst hi_eq
    exact c1_leaf_neg_242 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 243 := by omega
    subst hi_eq
    exact c1_leaf_neg_243 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 244 := by omega
    subst hi_eq
    exact c1_leaf_neg_244 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 245 := by omega
    subst hi_eq
    exact c1_leaf_neg_245 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 246 := by omega
    subst hi_eq
    exact c1_leaf_neg_246 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 247 := by omega
    subst hi_eq
    exact c1_leaf_neg_247 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 248 := by omega
    subst hi_eq
    exact c1_leaf_neg_248 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 249 := by omega
    subst hi_eq
    exact c1_leaf_neg_249 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 250 := by omega
    subst hi_eq
    exact c1_leaf_neg_250 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 251 := by omega
    subst hi_eq
    exact c1_leaf_neg_251 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 252 := by omega
    subst hi_eq
    exact c1_leaf_neg_252 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 253 := by omega
    subst hi_eq
    exact c1_leaf_neg_253 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 254 := by omega
    subst hi_eq
    exact c1_leaf_neg_254 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 255 := by omega
    subst hi_eq
    exact c1_leaf_neg_255 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
