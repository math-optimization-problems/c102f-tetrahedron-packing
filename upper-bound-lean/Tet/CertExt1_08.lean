module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
public import Tet.Chart1PackCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tet.CertExt2M3

@[expose] public section

namespace Tet

private theorem c1_chk_128 : checkLeafEd 11 12 32 16 15 14 15 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_128 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 128 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 128)
    (htri : InTri2D (leafEdges 128) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 128 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 128 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 128 = ((0, 8, -1), (-16, -16, 15), (4, 0, -3)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 11 12 32 16 15 14 15 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_128
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (-16 : ℝ) * p2 + (15 : ℝ)) / (1 : ℝ)))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((12 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_129 : checkLeafEd 10 11 32 16 15 15 16 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_129 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 129 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 129)
    (htri : InTri2D (leafEdges 129) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 129 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 129 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 129 = ((0, 8, -1), (-8, -16, 9), (16, 16, -15)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 32 16 15 15 16 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_129
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (16 : ℝ) * p2 + (-15 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_130 : checkLeafEd 22 23 64 16 15 15 16 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_130 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 130 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 130)
    (htri : InTri2D (leafEdges 130) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 130 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 130 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 130 = ((0, 8, -1), (-8, -16, 9), (16, 16, -15)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 22 23 64 16 15 15 16 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_130
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (16 : ℝ) * p2 + (-15 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((22 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_131 : checkLeafEd 23 24 64 16 15 15 16 3 2 2 = true := by decide +kernel

private theorem c1_leaf_neg_131 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 131 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 131)
    (htri : InTri2D (leafEdges 131) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 131 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 131 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 131 = ((0, 8, -1), (-8, -16, 9), (16, 16, -15)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 64 16 15 15 16 3 2 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_131
    (l0 := (((0 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (-16 : ℝ) * p2 + (9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (16 : ℝ) * p2 + (-15 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_132 : checkLeafEd 10 11 32 16 16 15 16 3 3 2 = true := by decide +kernel

private theorem c1_leaf_neg_132 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 132 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 132)
    (htri : InTri2D (leafEdges 132) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 132 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 132 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 132 = ((8, 16, -9), (-1, -1, 1), (0, -16, 3)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 32 16 16 15 16 3 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_132
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_133 : checkLeafEd 22 23 64 32 32 30 31 6 6 5 = true := by decide +kernel

private theorem c1_leaf_neg_133 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 133 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 133)
    (htri : InTri2D (leafEdges 133) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 133 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 133 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 133 = ((8, 16, -9), (-16, 0, 13), (0, -16, 3)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 22 23 64 32 32 30 31 6 6 5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_133
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (0 : ℝ) * p2 + (13 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((22 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_134 : checkLeafEd 23 24 64 32 32 30 31 6 6 5 = true := by decide +kernel

private theorem c1_leaf_neg_134 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 134 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 134)
    (htri : InTri2D (leafEdges 134) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 134 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 134 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 134 = ((8, 16, -9), (-16, 0, 13), (0, -16, 3)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 64 32 32 30 31 6 6 5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_134
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-16 : ℝ) * p1 + (0 : ℝ) * p2 + (13 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (3 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_135 : checkLeafEd 22 23 64 32 32 31 32 6 5 4 = true := by decide +kernel

private theorem c1_leaf_neg_135 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 135 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 135)
    (htri : InTri2D (leafEdges 135) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 135 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 135 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 135 = ((8, 16, -9), (-1, -1, 1), (16, 0, -13)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 22 23 64 32 32 31 32 6 5 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_135
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (0 : ℝ) * p2 + (-13 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((22 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_136 : checkLeafEd 23 24 64 32 32 31 32 6 5 4 = true := by decide +kernel

private theorem c1_leaf_neg_136 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 136 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 136)
    (htri : InTri2D (leafEdges 136) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 136 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 136 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 136 = ((8, 16, -9), (-1, -1, 1), (16, 0, -13)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 64 32 32 31 32 6 5 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_136
    (l0 := (((8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (32 : ℝ))))
    (l2 := (((16 : ℝ) * p1 + (0 : ℝ) * p2 + (-13 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_137 : checkLeafEd 10 11 32 16 16 15 16 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_137 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 137 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 137)
    (htri : InTri2D (leafEdges 137) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 137 = ((5 : ℝ) / (16 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 137 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 137 = ((0, 16, -3), (-1, -1, 1), (4, 0, -3)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 10 11 32 16 16 15 16 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_137
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((10 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((5 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((11 : Nat) : ℝ) / ((32 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_138 : checkLeafEd 22 23 64 16 16 15 16 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_138 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 138 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 138)
    (htri : InTri2D (leafEdges 138) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 138 = ((11 : ℝ) / (32 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 138 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 138 = ((0, 16, -3), (-1, -1, 1), (4, 0, -3)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 22 23 64 16 16 15 16 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_138
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((22 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((11 : ℝ) / (32 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_139 : checkLeafEd 23 24 64 16 16 15 16 4 3 3 = true := by decide +kernel

private theorem c1_leaf_neg_139 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 139 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 139)
    (htri : InTri2D (leafEdges 139) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 139 = ((23 : ℝ) / (64 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 139 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 139 = ((0, 16, -3), (-1, -1, 1), (4, 0, -3)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 23 24 64 16 16 15 16 4 3 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_139
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-3 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((4 : ℝ) * p1 + (0 : ℝ) * p2 + (-3 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((23 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((23 : ℝ) / (64 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((24 : Nat) : ℝ) / ((64 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_140 : checkLeafEd 3 4 8 8 8 6 7 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_140 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 140 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 140)
    (htri : InTri2D (leafEdges 140) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 140 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 140 = ((1 : ℝ) / (2 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 140 = ((1, 2, -1), (-4, 0, 3), (0, -4, 1)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 3 4 8 8 8 6 7 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_140
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (4 : ℝ))))
    (l1 := (((-4 : ℝ) * p1 + (0 : ℝ) * p2 + (3 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-4 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = ((1 : ℝ) / (2 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_141 : checkLeafEd 6 7 16 16 16 14 15 2 2 1 = true := by decide +kernel

private theorem c1_leaf_neg_141 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 141 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 141)
    (htri : InTri2D (leafEdges 141) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 141 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 141 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 141 = ((1, 2, -1), (-8, 0, 7), (0, -8, 1)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 16 16 16 14 15 2 2 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_141
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (8 : ℝ))))
    (l1 := (((-8 : ℝ) * p1 + (0 : ℝ) * p2 + (7 : ℝ)) / (1 : ℝ)))
    (l2 := (((0 : ℝ) * p1 + (-8 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_142 : checkLeafEd 6 7 16 16 16 15 16 1 1 0 = true := by decide +kernel

private theorem c1_leaf_neg_142 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 142 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 142)
    (htri : InTri2D (leafEdges 142) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 142 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 142 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 142 = ((1, 2, -1), (-1, -1, 1), (0, -16, 1)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 16 16 16 15 16 1 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_142
    (l0 := (((1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((0 : ℝ) * p1 + (-16 : ℝ) * p2 + (1 : ℝ)) / (1 : ℝ)))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

private theorem c1_chk_143 : checkLeafEd 6 7 16 16 16 15 16 2 1 1 = true := by decide +kernel

private theorem c1_leaf_neg_143 {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo 143 ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi 143)
    (htri : InTri2D (leafEdges 143) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  rw [show leafVLo 143 = ((3 : ℝ) / (8 : ℝ)) by unfold leafVLo leafVLo_b8; norm_num] at hv_lo
  rw [show leafVHi 143 = ((7 : ℝ) / (16 : ℝ)) by unfold leafVHi leafVHi_b8; norm_num] at hv_hi
  rw [InTri2D, show leafEdges 143 = ((0, 16, -1), (-1, -1, 1), (8, 0, -7)) by unfold leafEdges leafEdges_b8; rfl] at htri
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hp1_eq : y1 ^ 2 / y0 ^ 2 = p1 + p2 := by dsimp [p1, p2]; ring
  dsimp only at htri
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at htri
  rcases htri with ⟨he0, he1, he2⟩
  refine chart1_leaf_ed_neg 6 7 16 16 16 15 16 2 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) c1_chk_143
    (l0 := (((0 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ)) / (1 : ℝ)))
    (l1 := (((-1 : ℝ) * p1 + (-1 : ℝ) * p2 + (1 : ℝ)) / ((1 : ℝ) / (16 : ℝ))))
    (l2 := (((8 : ℝ) * p1 + (0 : ℝ) * p2 + (-7 : ℝ)) / ((1 : ℝ) / (2 : ℝ))))
    hy0 (div_nonneg he0 (by norm_num)) (div_nonneg he1 (by norm_num)) (div_nonneg he2 (by norm_num))
    (by ring)
    (by rw [show ((6 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((3 : ℝ) / (8 : ℝ)) by norm_num]; exact hv_lo)
    (by rw [show ((7 : Nat) : ℝ) / ((16 : Nat) : ℝ) = ((7 : ℝ) / (16 : ℝ)) by norm_num]; exact hv_hi)
    (by rw [hp1_eq]; ring)
    (by dsimp [p2]; ring)

theorem chart1_shard_08_neg {i : Nat} (hlo : 128 ≤ i) (hhi : i < 144)
    {y0 y1 y2 : ℝ} (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hv_lo : leafVLo i ≤ ((441 : ℝ) / 100) / y0 ^ 2)
    (hv_hi : ((441 : ℝ) / 100) / y0 ^ 2 ≤ leafVHi i)
    (htri : InTri2D (leafEdges i) (y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2) (y2 ^ 2 / y0 ^ 2)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  match h : i - 128 with
  | 0 =>
    have hi_eq : i = 128 := by omega
    subst hi_eq
    exact c1_leaf_neg_128 hy0 hv_lo hv_hi htri
  | 1 =>
    have hi_eq : i = 129 := by omega
    subst hi_eq
    exact c1_leaf_neg_129 hy0 hv_lo hv_hi htri
  | 2 =>
    have hi_eq : i = 130 := by omega
    subst hi_eq
    exact c1_leaf_neg_130 hy0 hv_lo hv_hi htri
  | 3 =>
    have hi_eq : i = 131 := by omega
    subst hi_eq
    exact c1_leaf_neg_131 hy0 hv_lo hv_hi htri
  | 4 =>
    have hi_eq : i = 132 := by omega
    subst hi_eq
    exact c1_leaf_neg_132 hy0 hv_lo hv_hi htri
  | 5 =>
    have hi_eq : i = 133 := by omega
    subst hi_eq
    exact c1_leaf_neg_133 hy0 hv_lo hv_hi htri
  | 6 =>
    have hi_eq : i = 134 := by omega
    subst hi_eq
    exact c1_leaf_neg_134 hy0 hv_lo hv_hi htri
  | 7 =>
    have hi_eq : i = 135 := by omega
    subst hi_eq
    exact c1_leaf_neg_135 hy0 hv_lo hv_hi htri
  | 8 =>
    have hi_eq : i = 136 := by omega
    subst hi_eq
    exact c1_leaf_neg_136 hy0 hv_lo hv_hi htri
  | 9 =>
    have hi_eq : i = 137 := by omega
    subst hi_eq
    exact c1_leaf_neg_137 hy0 hv_lo hv_hi htri
  | 10 =>
    have hi_eq : i = 138 := by omega
    subst hi_eq
    exact c1_leaf_neg_138 hy0 hv_lo hv_hi htri
  | 11 =>
    have hi_eq : i = 139 := by omega
    subst hi_eq
    exact c1_leaf_neg_139 hy0 hv_lo hv_hi htri
  | 12 =>
    have hi_eq : i = 140 := by omega
    subst hi_eq
    exact c1_leaf_neg_140 hy0 hv_lo hv_hi htri
  | 13 =>
    have hi_eq : i = 141 := by omega
    subst hi_eq
    exact c1_leaf_neg_141 hy0 hv_lo hv_hi htri
  | 14 =>
    have hi_eq : i = 142 := by omega
    subst hi_eq
    exact c1_leaf_neg_142 hy0 hv_lo hv_hi htri
  | 15 =>
    have hi_eq : i = 143 := by omega
    subst hi_eq
    exact c1_leaf_neg_143 hy0 hv_lo hv_hi htri
  | _ + 16 => omega

end Tet
