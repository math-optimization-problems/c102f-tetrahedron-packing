module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_08

@[expose] public section

namespace Tet

private theorem c1_chk_160 : checkLeafEd 7 8 8 32 2 1 2 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_160 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 160 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 160)
    (htri : InTri2D (leafEdges 160) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 160 = ((7 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 160 = (1 : ℝ) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 160 = ((16, 32, -1), (-16, -16, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 8 32 2 1 2 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_160
    (l0 := (((16 : ℝ) * p1 + (32 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-16 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((7 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((8 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_161 : checkLeafEd 7 8 8 16 1 1 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_161 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 161 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 161)
    (htri : InTri2D (leafEdges 161) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 161 = ((7 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 161 = (1 : ℝ) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 161 = ((0, 1, 0), (-8, -16, 1), (16, 16, -1)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 8 16 1 1 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_161
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((7 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((8 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_162 : checkLeafEd 7 8 8 16 2 1 2 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_162 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 162 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 162)
    (htri : InTri2D (leafEdges 162) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 162 = ((7 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 162 = (1 : ℝ) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 162 = ((8, 16, -1), (-8, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 8 16 2 1 2 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_162
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((7 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((8 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_163 : checkLeafEd 3 4 4 8 1 1 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_163 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 163 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 163)
    (htri : InTri2D (leafEdges 163) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 163 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 163 = (1 : ℝ) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 163 = ((0, 1, 0), (-4, -8, 1), (8, 8, -1)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 4 8 1 1 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_163
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_164 : checkLeafEd 3 4 4 8 2 1 2 2 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_164 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 164 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 164)
    (htri : InTri2D (leafEdges 164) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 164 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 164 = (1 : ℝ) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 164 = ((4, 8, -1), (-4, -4, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 4 8 2 1 2 2 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_164
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_165 : checkLeafEd 1 2 2 4 1 1 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_165 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 165 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 165)
    (htri : InTri2D (leafEdges 165) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 165 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 165 = (1 : ℝ) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 165 = ((0, 1, 0), (-2, -4, 1), (4, 4, -1)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 1 2 2 4 1 1 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_165
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((1 : Nat) : ℝ) / ((2 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((2 : Nat) : ℝ) / ((2 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_166 : checkLeafEd 2 3 4 4 2 1 2 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_166 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 166 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 166)
    (htri : InTri2D (leafEdges 166) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 166 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 166 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 166 = ((2, 4, -1), (-2, -2, 1), (0, -4, 1)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 4 4 2 1 2 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_166
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_167 : checkLeafEd 4 5 8 8 3 2 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_167 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 167 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 167)
    (htri : InTri2D (leafEdges 167) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 167 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 167 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 167 = ((0, 4, -1), (-4, -8, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 8 3 2 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_167
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_168 : checkLeafEd 4 5 8 8 4 3 4 3 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_168 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 168 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 168)
    (htri : InTri2D (leafEdges 168) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 168 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 168 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 168 = ((4, 8, -3), (-2, -2, 1), (0, -8, 3)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 8 4 3 4 3 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_168
    (l0 := (((4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_169 : checkLeafEd 8 9 16 16 7 6 8 7 6 6 = true := by decide +kernel

private theorem c1_leaf_neg_169 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 169 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 169)
    (htri : InTri2D (leafEdges 169) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 169 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 169 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 169 = ((0, 8, -3), (-8, -16, 7), (1, 0, 0)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 16 16 7 6 8 7 6 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_169
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_170 : checkLeafEd 8 9 16 16 8 7 8 7 7 6 = true := by decide +kernel

private theorem c1_leaf_neg_170 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 170 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 170)
    (htri : InTri2D (leafEdges 170) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 170 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 170 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 170 = ((8, 16, -7), (-2, -2, 1), (0, -16, 7)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 8 9 16 16 8 7 8 7 7 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_170
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_171 : checkLeafEd 32 33 64 16 8 7 8 8 7 7 = true := by decide +kernel

private theorem c1_leaf_neg_171 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 171 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 171)
    (htri : InTri2D (leafEdges 171) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 171 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 171 = ((33 : ℝ) / (64 : ℝ)) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 171 = ((0, 16, -7), (-2, -2, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 32 33 64 16 8 7 8 8 7 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_171
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((32 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((33 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((33 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_172 : checkLeafEd 33 34 64 16 8 7 8 8 7 7 = true := by decide +kernel

private theorem c1_leaf_neg_172 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 172 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 172)
    (htri : InTri2D (leafEdges 172) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 172 = ((33 : ℝ) / (64 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 172 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 172 = ((0, 16, -7), (-2, -2, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 33 34 64 16 8 7 8 8 7 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_172
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((33 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((33 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((34 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_173 : checkLeafEd 17 18 32 16 8 7 8 8 7 7 = true := by decide +kernel

private theorem c1_leaf_neg_173 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 173 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 173)
    (htri : InTri2D (leafEdges 173) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 173 = ((17 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 173 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 173 = ((0, 16, -7), (-2, -2, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 17 18 32 16 8 7 8 8 7 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_173
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((17 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((17 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((18 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_174 : checkLeafEd 9 10 16 8 4 3 4 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_174 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 174 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 174)
    (htri : InTri2D (leafEdges 174) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 174 = ((9 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 174 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 174 = ((0, 8, -3), (-2, -2, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 9 10 16 8 4 3 4 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_174
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((9 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((9 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_175 : checkLeafEd 5 6 8 4 2 1 2 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_175 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 175 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 175)
    (htri : InTri2D (leafEdges 175) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 175 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b10; norm_num] at hv_lo
  rw [show leafVHi 175 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b10; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 175 = ((0, 4, -1), (-2, -2, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b10; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 8 4 2 1 2 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_175
    (l0 := (((0 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_10_neg {i : Nat} (hlo : 160 ≤ i) (hhi : i < 176)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 160 with
  | 0 =>
    have hi_eq : i = 160 := by omega
    subst hi_eq
    exact c1_leaf_neg_160 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 161 := by omega
    subst hi_eq
    exact c1_leaf_neg_161 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 162 := by omega
    subst hi_eq
    exact c1_leaf_neg_162 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 163 := by omega
    subst hi_eq
    exact c1_leaf_neg_163 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 164 := by omega
    subst hi_eq
    exact c1_leaf_neg_164 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 165 := by omega
    subst hi_eq
    exact c1_leaf_neg_165 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 166 := by omega
    subst hi_eq
    exact c1_leaf_neg_166 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 167 := by omega
    subst hi_eq
    exact c1_leaf_neg_167 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 168 := by omega
    subst hi_eq
    exact c1_leaf_neg_168 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 169 := by omega
    subst hi_eq
    exact c1_leaf_neg_169 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 170 := by omega
    subst hi_eq
    exact c1_leaf_neg_170 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 171 := by omega
    subst hi_eq
    exact c1_leaf_neg_171 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 172 := by omega
    subst hi_eq
    exact c1_leaf_neg_172 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 173 := by omega
    subst hi_eq
    exact c1_leaf_neg_173 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 174 := by omega
    subst hi_eq
    exact c1_leaf_neg_174 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 175 := by omega
    subst hi_eq
    exact c1_leaf_neg_175 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
