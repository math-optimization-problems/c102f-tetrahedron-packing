module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_04

@[expose] public section

namespace Tet

private theorem c1_chk_144 : checkLeafEd 7 8 16 16 16 14 15 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_144 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 144 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 144)
    (htri : InTri2D (leafEdges 144) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 144 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 144 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 144 = ((1, 2, -1), (-8, 0, 7), (0, -8, 1)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 16 16 14 15 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_144
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (0 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_145 : checkLeafEd 7 8 16 32 32 30 32 1 2 0 = true := by decide +kernel

private theorem c1_leaf_neg_145 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 145 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 145)
    (htri : InTri2D (leafEdges 145) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 145 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 145 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 145 = ((1, 2, -1), (-1, -1, 1), (-16, -48, 17)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 32 32 30 32 1 2 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_145
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((-16 : ℝ) * p1 + (-48 : ℝ) * p2 + (17 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_146 : checkLeafEd 7 8 16 32 32 30 32 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_146 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 146 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 146)
    (htri : InTri2D (leafEdges 146) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 146 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 146 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 146 = ((16, 48, -17), (-1, -1, 1), (0, -16, 1)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 32 32 30 32 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_146
    (l0 := (((16 : ℝ) * p1 + (48 : ℝ) * p2 + (-17 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_147 : checkLeafEd 7 8 16 16 16 15 16 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_147 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 147 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 147)
    (htri : InTri2D (leafEdges 147) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 147 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 147 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 147 = ((0, 16, -1), (-1, -1, 1), (8, 0, -7)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 16 16 16 15 16 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_147
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (0 : ℝ) * p2 + (-7 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_148 : checkLeafEd 3 4 8 8 8 7 8 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_148 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 148 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 148)
    (htri : InTri2D (leafEdges 148) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 148 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 148 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 148 = ((0, 8, -1), (-1, -1, 1), (4, 0, -3)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 8 8 7 8 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_148
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_149 : checkLeafEd 2 3 8 4 4 2 4 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_149 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 149 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 149)
    (htri : InTri2D (leafEdges 149) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 149 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 149 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 149 = ((2, 6, -3), (-1, -1, 1), (0, -2, 1)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 4 4 2 4 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_149
    (l0 := (((2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_150 : checkLeafEd 3 4 8 4 4 2 4 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_150 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 150 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 150)
    (htri : InTri2D (leafEdges 150) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 150 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 150 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 150 = ((2, 6, -3), (-1, -1, 1), (0, -2, 1)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 4 4 2 4 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_150
    (l0 := (((2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_151 : checkLeafEd 0 1 4 4 3 2 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_151 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 151 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 151)
    (htri : InTri2D (leafEdges 151) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 151 = (0 : ℝ) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 151 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 151 = ((0, 2, -1), (-2, -4, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 4 4 3 2 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_151
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_152 : checkLeafEd 2 3 8 4 3 2 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_152 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 152 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 152)
    (htri : InTri2D (leafEdges 152) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 152 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 152 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 152 = ((0, 2, -1), (-2, -4, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 4 3 2 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_152
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_153 : checkLeafEd 3 4 8 4 3 2 4 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_153 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 153 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 153)
    (htri : InTri2D (leafEdges 153) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 153 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 153 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 153 = ((0, 2, -1), (-2, -4, 3), (1, 0, 0)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 4 3 2 4 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_153
    (l0 := (((0 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-2 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_154 : checkLeafEd 0 1 4 4 4 3 4 4 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_154 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 154 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 154)
    (htri : InTri2D (leafEdges 154) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 154 = (0 : ℝ) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 154 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 154 = ((2, 4, -3), (-1, -1, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 0 1 4 4 4 3 4 4 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_154
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((0 : Nat) : ℝ) / ((4 : Nat) : ℝ) = (0 : ℝ) by norm_num]; exact hv_lo)
    (by rw [show ((1 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_155 : checkLeafEd 2 3 8 4 4 3 4 4 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_155 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 155 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 155)
    (htri : InTri2D (leafEdges 155) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 155 = ((1 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 155 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 155 = ((2, 4, -3), (-1, -1, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 8 4 4 3 4 4 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_155
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_156 : checkLeafEd 3 4 8 4 4 3 4 4 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_156 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 156 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 156)
    (htri : InTri2D (leafEdges 156) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 156 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 156 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 156 = ((2, 4, -3), (-1, -1, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 4 4 3 4 4 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_156
    (l0 := (((2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_157 : checkLeafEd 2 3 4 4 1 0 1 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_157 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 157 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 157)
    (htri : InTri2D (leafEdges 157) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 157 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 157 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 157 = ((0, 1, 0), (-4, -4, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 4 4 1 0 1 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_157
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_158 : checkLeafEd 6 7 8 8 1 0 1 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_158 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 158 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 158)
    (htri : InTri2D (leafEdges 158) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 158 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 158 = ((7 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 158 = ((0, 1, 0), (-8, -8, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 8 8 1 0 1 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_158
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((7 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_159 : checkLeafEd 7 8 8 32 1 0 2 1 0 0 = true := by decide +kernel

private theorem c1_leaf_neg_159 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 159 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 159)
    (htri : InTri2D (leafEdges 159) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 159 = ((7 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b9; norm_num] at hv_lo
  rw [show leafVHi 159 = (1 : ℝ) by unfold leafVHi leafVHi_b9; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 159 = ((0, 1, 0), (-16, -32, 1), (1, 0, 0)) by unfold leafEdges leafEdges_b9; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 7 8 8 32 1 0 2 1 0 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_159
    (l0 := (((0 : ℝ) * p1 + (1 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (-32 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    (l2 := (((1 : ℝ) * p1 + (0 : ℝ) * p2 + (0 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((7 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((7 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((8 : Nat) : ℝ) / ((8 : Nat) : ℝ) = (1 : ℝ) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_09_neg {i : Nat} (hlo : 144 ≤ i) (hhi : i < 160)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 144 with
  | 0 =>
    have hi_eq : i = 144 := by omega
    subst hi_eq
    exact c1_leaf_neg_144 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 145 := by omega
    subst hi_eq
    exact c1_leaf_neg_145 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 146 := by omega
    subst hi_eq
    exact c1_leaf_neg_146 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 147 := by omega
    subst hi_eq
    exact c1_leaf_neg_147 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 148 := by omega
    subst hi_eq
    exact c1_leaf_neg_148 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 149 := by omega
    subst hi_eq
    exact c1_leaf_neg_149 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 150 := by omega
    subst hi_eq
    exact c1_leaf_neg_150 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 151 := by omega
    subst hi_eq
    exact c1_leaf_neg_151 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 152 := by omega
    subst hi_eq
    exact c1_leaf_neg_152 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 153 := by omega
    subst hi_eq
    exact c1_leaf_neg_153 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 154 := by omega
    subst hi_eq
    exact c1_leaf_neg_154 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 155 := by omega
    subst hi_eq
    exact c1_leaf_neg_155 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 156 := by omega
    subst hi_eq
    exact c1_leaf_neg_156 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 157 := by omega
    subst hi_eq
    exact c1_leaf_neg_157 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 158 := by omega
    subst hi_eq
    exact c1_leaf_neg_158 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 159 := by omega
    subst hi_eq
    exact c1_leaf_neg_159 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
