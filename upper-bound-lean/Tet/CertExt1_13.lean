module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt1_14

@[expose] public section

namespace Tet

private theorem c1_chk_208 : checkLeafEd 4 5 8 8 6 5 6 4 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_208 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 208 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 208)
    (htri : InTri2D (leafEdges 208) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 208 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 208 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 208 = ((1, 2, -1), (-4, -4, 3), (4, 0, -1)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 8 6 5 6 4 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_208
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_209 : checkLeafEd 5 6 8 4 3 2 3 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_209 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 209 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 209)
    (htri : InTri2D (leafEdges 209) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 209 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 209 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 209 = ((1, 2, -1), (-4, -4, 3), (0, -2, 1)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 8 4 3 2 3 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_209
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (-4 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_210 : checkLeafEd 2 3 4 4 4 3 3 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_210 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 210 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 210)
    (htri : InTri2D (leafEdges 210) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 210 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 210 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 210 = ((4, 4, -3), (-2, 0, 1), (0, -2, 1)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 2 3 4 4 4 3 3 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_210
    (l0 := (((4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-2 : ℝ) * p1 + (0 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-2 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((2 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((3 : Nat) : ℝ) / ((4 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_211 : checkLeafEd 4 5 8 8 8 6 7 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_211 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 211 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 211)
    (htri : InTri2D (leafEdges 211) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 211 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 211 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 211 = ((1, 2, -1), (-4, 0, 3), (0, -4, 1)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 8 8 6 7 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_211
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_212 : checkLeafEd 4 5 8 16 16 14 16 1 2 0 = true := by decide +kernel

private theorem c1_leaf_neg_212 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 212 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 212)
    (htri : InTri2D (leafEdges 212) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 212 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 212 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 212 = ((1, 2, -1), (-1, -1, 1), (-8, -24, 9)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 16 16 14 16 1 2 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_212
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((-8 : ℝ) * p1 + (-24 : ℝ) * p2 + (9 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_213 : checkLeafEd 4 5 8 16 16 14 16 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_213 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 213 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 213)
    (htri : InTri2D (leafEdges 213) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 213 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 213 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 213 = ((8, 24, -9), (-1, -1, 1), (0, -8, 1)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 16 16 14 16 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_213
    (l0 := (((8 : ℝ) * p1 + (24 : ℝ) * p2 + (-9 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_214 : checkLeafEd 4 5 8 8 8 7 8 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_214 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 214 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 214)
    (htri : InTri2D (leafEdges 214) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 214 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 214 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 214 = ((0, 8, -1), (-1, -1, 1), (4, 0, -3)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 4 5 8 8 8 7 8 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_214
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_215 : checkLeafEd 5 6 8 8 8 6 7 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_215 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 215 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 215)
    (htri : InTri2D (leafEdges 215) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 215 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 215 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 215 = ((1, 2, -1), (-4, 0, 3), (0, -4, 1)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 8 8 8 6 7 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_215
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_216 : checkLeafEd 10 11 16 8 8 7 8 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_216 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 216 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 216)
    (htri : InTri2D (leafEdges 216) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 216 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 216 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 216 = ((1, 2, -1), (-1, -1, 1), (0, -8, 1)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 16 8 8 7 8 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_216
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_217 : checkLeafEd 11 12 16 16 16 14 15 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_217 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 217 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 217)
    (htri : InTri2D (leafEdges 217) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 217 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 217 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 217 = ((1, 2, -1), (-8, 0, 7), (0, -8, 1)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 11 12 16 16 16 14 15 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_217
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (0 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((12 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_218 : checkLeafEd 22 23 32 16 16 15 16 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_218 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 218 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 218)
    (htri : InTri2D (leafEdges 218) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 218 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 218 = ((23 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 218 = ((1, 2, -1), (-1, -1, 1), (0, -16, 1)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 22 23 32 16 16 15 16 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_218
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((22 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((23 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((23 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_219 : checkLeafEd 23 24 32 32 32 30 31 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_219 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 219 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 219)
    (htri : InTri2D (leafEdges 219) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 219 = ((23 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 219 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 219 = ((1, 2, -1), (-16, 0, 15), (0, -16, 1)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 32 32 32 30 31 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_219
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (0 : ℝ) * p2 + (15 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((23 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_220 : checkLeafEd 23 24 32 32 32 31 32 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_220 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 220 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 220)
    (htri : InTri2D (leafEdges 220) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 220 = ((23 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 220 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 220 = ((1, 2, -1), (-1, -1, 1), (0, -32, 1)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 32 32 32 31 32 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_220
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-32 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((23 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_221 : checkLeafEd 23 24 32 32 32 31 32 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_221 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 221 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 221)
    (htri : InTri2D (leafEdges 221) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 221 = ((23 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 221 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 221 = ((0, 32, -1), (-1, -1, 1), (16, 0, -15)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 32 32 32 31 32 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_221
    (l0 := (((0 : ℝ) * p1 + (32 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (0 : ℝ) * p2 + (-15 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((23 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_222 : checkLeafEd 11 12 16 16 16 15 16 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_222 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 222 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 222)
    (htri : InTri2D (leafEdges 222) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 222 = ((11 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 222 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 222 = ((0, 16, -1), (-1, -1, 1), (8, 0, -7)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 11 12 16 16 16 15 16 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_222
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (0 : ℝ) * p2 + (-7 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((11 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((11 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((12 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_223 : checkLeafEd 5 6 8 8 8 7 8 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_223 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 223 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 223)
    (htri : InTri2D (leafEdges 223) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 223 = ((5 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b13; norm_num] at hv_lo
  rw [show leafVHi 223 = ((3 : ℝ) / (4 : ℝ)) by unfold leafVHi leafVHi_b13; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 223 = ((0, 8, -1), (-1, -1, 1), (4, 0, -3)) by unfold leafEdges leafEdges_b13; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 5 6 8 8 8 7 8 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_223
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((5 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((5 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((6 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (4 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_13_neg {i : Nat} (hlo : 208 ≤ i) (hhi : i < 224)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 208 with
  | 0 =>
    have hi_eq : i = 208 := by omega
    subst hi_eq
    exact c1_leaf_neg_208 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 209 := by omega
    subst hi_eq
    exact c1_leaf_neg_209 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 210 := by omega
    subst hi_eq
    exact c1_leaf_neg_210 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 211 := by omega
    subst hi_eq
    exact c1_leaf_neg_211 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 212 := by omega
    subst hi_eq
    exact c1_leaf_neg_212 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 213 := by omega
    subst hi_eq
    exact c1_leaf_neg_213 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 214 := by omega
    subst hi_eq
    exact c1_leaf_neg_214 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 215 := by omega
    subst hi_eq
    exact c1_leaf_neg_215 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 216 := by omega
    subst hi_eq
    exact c1_leaf_neg_216 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 217 := by omega
    subst hi_eq
    exact c1_leaf_neg_217 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 218 := by omega
    subst hi_eq
    exact c1_leaf_neg_218 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 219 := by omega
    subst hi_eq
    exact c1_leaf_neg_219 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 220 := by omega
    subst hi_eq
    exact c1_leaf_neg_220 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 221 := by omega
    subst hi_eq
    exact c1_leaf_neg_221 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 222 := by omega
    subst hi_eq
    exact c1_leaf_neg_222 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 223 := by omega
    subst hi_eq
    exact c1_leaf_neg_223 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
