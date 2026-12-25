module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart1Cover
public import Tet.Chart1LeafCore
import Tet.CertExt1_00
import Tet.CertExt1_01
import Tet.CertExt1_02
import Tet.CertExt1_03
import Tet.CertExt1_04
import Tet.CertExt1_05
import Tet.CertExt1_06
import Tet.CertExt1_07
import Tet.CertExt1_08
import Tet.CertExt1_09
import Tet.CertExt1_10
import Tet.CertExt1_11
import Tet.CertExt1_12
import Tet.CertExt1_13
import Tet.CertExt1_14
import Tet.CertExt1_15
import Tet.CertExt1_16
import Tet.CertExt1_17

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Tet

theorem chart1_neg {y0 y1 y2 : ℝ} (hy2 : 0 ≤ y2) (hy12 : y2 ≤ y1) (hy01 : y1 ≤ y0)
    (hcut : (21 : ℝ) / 10 ≤ y0) : P_monom_scaled y0 y1 y2 < 0 := by
  have hy0_pos : (0 : ℝ) < y0 := by linarith
  have hy0_sq_pos : (0 : ℝ) < y0 ^ 2 := sq_pos_of_pos hy0_pos
  set v : ℝ := ((441 : ℝ) / 100) / y0 ^ 2
  set p1 : ℝ := y1 ^ 2 / y0 ^ 2 - y2 ^ 2 / y0 ^ 2
  set p2 : ℝ := y2 ^ 2 / y0 ^ 2
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv1 : v ≤ 1 := by
    dsimp [v]
    rw [div_le_one hy0_sq_pos]
    nlinarith
  have hp2 : 0 ≤ p2 := by dsimp [p2]; positivity
  have hp1 : 0 ≤ p1 := by
    dsimp [p1]
    have hsq : y2 ^ 2 ≤ y1 ^ 2 := by nlinarith
    have := div_le_div_of_nonneg_right hsq hy0_sq_pos.le
    linarith
  have hp12 : p1 + p2 ≤ 1 := by
    dsimp [p1, p2]
    have hsq : y1 ^ 2 ≤ y0 ^ 2 := by nlinarith
    have := div_le_div_of_nonneg_right hsq hy0_sq_pos.le
    rw [div_self hy0_sq_pos.ne'] at this
    linarith
  rcases chart1_find_leaf hv0 hv1 hp1 hp2 hp12 with ⟨i, hi, hv_lo, hv_hi, htri⟩
  match hs : i / 16 with
  | 0 => exact chart1_shard_00_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 1 => exact chart1_shard_01_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 2 => exact chart1_shard_02_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 3 => exact chart1_shard_03_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 4 => exact chart1_shard_04_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 5 => exact chart1_shard_05_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 6 => exact chart1_shard_06_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 7 => exact chart1_shard_07_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 8 => exact chart1_shard_08_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 9 => exact chart1_shard_09_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 10 => exact chart1_shard_10_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 11 => exact chart1_shard_11_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 12 => exact chart1_shard_12_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 13 => exact chart1_shard_13_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 14 => exact chart1_shard_14_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 15 => exact chart1_shard_15_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 16 => exact chart1_shard_16_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | 17 => exact chart1_shard_17_neg (by omega) (by omega) hcut hv_lo hv_hi htri
  | _ + 18 => omega

end Tet
