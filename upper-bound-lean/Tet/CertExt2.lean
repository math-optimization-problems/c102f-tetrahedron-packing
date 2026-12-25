module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart2Core
public import Tet.CertExt2H
public import Tet.CertExt2G

@[expose] public section

namespace Tet

private theorem c2_hH : ∀ d ∈ Finset.range 18, checkHSlice d (c2_H.getD d []) = true := by
  intro d hd
  have hd' : d < 18 := Finset.mem_range.mp hd
  match d with
  | 0 => simpa [c2_H] using c2_chkH_0
  | 1 => simpa [c2_H] using c2_chkH_1
  | 2 => simpa [c2_H] using c2_chkH_2
  | 3 => simpa [c2_H] using c2_chkH_3
  | 4 => simpa [c2_H] using c2_chkH_4
  | 5 => simpa [c2_H] using c2_chkH_5
  | 6 => simpa [c2_H] using c2_chkH_6
  | 7 => simpa [c2_H] using c2_chkH_7
  | 8 => simpa [c2_H] using c2_chkH_8
  | 9 => simpa [c2_H] using c2_chkH_9
  | 10 => simpa [c2_H] using c2_chkH_10
  | 11 => simpa [c2_H] using c2_chkH_11
  | 12 => simpa [c2_H] using c2_chkH_12
  | 13 => simpa [c2_H] using c2_chkH_13
  | 14 => simpa [c2_H] using c2_chkH_14
  | 15 => simpa [c2_H] using c2_chkH_15
  | 16 => simpa [c2_H] using c2_chkH_16
  | 17 => simpa [c2_H] using c2_chkH_17
  | _ + 18 => omega

private theorem c2_hM1 : ∀ m ∈ Finset.range 35, checkM1Slice c2_H m (c2_M1 m) = true := by
  intro m hm
  have hm' : m < 35 := Finset.mem_range.mp hm
  match m with
  | 0 => exact c2_chkM1_0
  | 1 => exact c2_chkM1_1
  | 2 => exact c2_chkM1_2
  | 3 => exact c2_chkM1_3
  | 4 => exact c2_chkM1_4
  | 5 => exact c2_chkM1_5
  | 6 => exact c2_chkM1_6
  | 7 => exact c2_chkM1_7
  | 8 => exact c2_chkM1_8
  | 9 => exact c2_chkM1_9
  | 10 => exact c2_chkM1_10
  | 11 => exact c2_chkM1_11
  | 12 => exact c2_chkM1_12
  | 13 => exact c2_chkM1_13
  | 14 => exact c2_chkM1_14
  | 15 => exact c2_chkM1_15
  | 16 => exact c2_chkM1_16
  | 17 => exact c2_chkM1_17
  | 18 => exact c2_chkM1_18
  | 19 => exact c2_chkM1_19
  | 20 => exact c2_chkM1_20
  | 21 => exact c2_chkM1_21
  | 22 => exact c2_chkM1_22
  | 23 => exact c2_chkM1_23
  | 24 => exact c2_chkM1_24
  | 25 => exact c2_chkM1_25
  | 26 => exact c2_chkM1_26
  | 27 => exact c2_chkM1_27
  | 28 => exact c2_chkM1_28
  | 29 => exact c2_chkM1_29
  | 30 => exact c2_chkM1_30
  | 31 => exact c2_chkM1_31
  | 32 => exact c2_chkM1_32
  | 33 => exact c2_chkM1_33
  | 34 => exact c2_chkM1_34
  | _ + 35 => omega

private theorem c2_hG : ∀ m ∈ Finset.range 35,
    checkGSliceWithSplit m (computeGFromM1 (34 - m) (c2_M1 m)) (c2_Gk0.getD m []) (c2_Gk1.getD m []) = true := by
  intro m hm
  have hm' : m < 35 := Finset.mem_range.mp hm
  match m with
  | 0 => exact c2_chkG_0
  | 1 => exact c2_chkG_1
  | 2 => exact c2_chkG_2
  | 3 => exact c2_chkG_3
  | 4 => exact c2_chkG_4
  | 5 => exact c2_chkG_5
  | 6 => exact c2_chkG_6
  | 7 => exact c2_chkG_7
  | 8 => exact c2_chkG_8
  | 9 => exact c2_chkG_9
  | 10 => exact c2_chkG_10
  | 11 => exact c2_chkG_11
  | 12 => exact c2_chkG_12
  | 13 => exact c2_chkG_13
  | 14 => exact c2_chkG_14
  | 15 => exact c2_chkG_15
  | 16 => exact c2_chkG_16
  | 17 => exact c2_chkG_17
  | 18 => exact c2_chkG_18
  | 19 => exact c2_chkG_19
  | 20 => exact c2_chkG_20
  | 21 => exact c2_chkG_21
  | 22 => exact c2_chkG_22
  | 23 => exact c2_chkG_23
  | 24 => exact c2_chkG_24
  | 25 => exact c2_chkG_25
  | 26 => exact c2_chkG_26
  | 27 => exact c2_chkG_27
  | 28 => exact c2_chkG_28
  | 29 => exact c2_chkG_29
  | 30 => exact c2_chkG_30
  | 31 => exact c2_chkG_31
  | 32 => exact c2_chkG_32
  | 33 => exact c2_chkG_33
  | 34 => exact c2_chkG_34
  | _ + 35 => omega

theorem chart2_neg {y0 y1 y2 : ℝ} (hy2 : 0 ≤ y2) (hy12 : y2 ≤ y1) (hy01 : y1 ≤ y0)
    (hbelow : y0 < (21 : ℝ) / 10) (hsum : (21 : ℝ) / 5 ≤ y0 + y1 + y2) :
    P_monom_scaled y0 y1 y2 < 0 :=
  chart2_neg_of_split_cert c2_H rfl c2_hH c2_M1 c2_hM1 c2_Gk0 c2_Gk1 c2_hG
    c2_chkSub0 c2_chkSub1 hy2 hy12 hy01 (le_of_lt hbelow) hsum

end Tet
