module

public import Mathlib.Basic.Real.Basic
public import Tet.CohnElkies
public import Tet.GramW
public import Tet.WitnessData
public import Tet.CheckGram1
public import Tet.CheckGram2
public import Tet.CheckGram3
public import Tet.CheckGram4
public import Tet.CheckGram5
public import Tet.CheckGram6

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Tet

def W_KRON : Nat := 748288838313422294120286634350736906063837462003712
def W_KRON_P : Nat := 2722258935367507707706996859454145691648

private theorem hW_gram_bound : GRAM_L1_BOUND + Q_L1_BOUND < W_KRON * W_KRON := by decide +kernel
private theorem hW_pm_bound : Q_L1_BOUND + PM_L1_BOUND < W_KRON_P * W_KRON_P := by decide +kernel

private theorem chk_pm_0_0 : snatEq (evalPHInt W_KRON_P 0 0) (evalPMInt W_KRON_P 0 0) = true := by decide +kernel
private theorem chk_pm_1_0 : snatEq (evalPHInt W_KRON_P 1 0) (evalPMInt W_KRON_P 1 0) = true := by decide +kernel
private theorem chk_pm_2_0 : snatEq (evalPHInt W_KRON_P 2 0) (evalPMInt W_KRON_P 2 0) = true := by decide +kernel
private theorem chk_pm_3_0 : snatEq (evalPHInt W_KRON_P 3 0) (evalPMInt W_KRON_P 3 0) = true := by decide +kernel
private theorem chk_pm_4_0 : snatEq (evalPHInt W_KRON_P 4 0) (evalPMInt W_KRON_P 4 0) = true := by decide +kernel
private theorem chk_pm_5_0 : snatEq (evalPHInt W_KRON_P 5 0) (evalPMInt W_KRON_P 5 0) = true := by decide +kernel
private theorem chk_pm_6_0 : snatEq (evalPHInt W_KRON_P 6 0) (evalPMInt W_KRON_P 6 0) = true := by decide +kernel
private theorem chk_pm_7_0 : snatEq (evalPHInt W_KRON_P 7 0) (evalPMInt W_KRON_P 7 0) = true := by decide +kernel
private theorem chk_pm_8_0 : snatEq (evalPHInt W_KRON_P 8 0) (evalPMInt W_KRON_P 8 0) = true := by decide +kernel
private theorem chk_pm_1_1 : snatEq (evalPHInt W_KRON_P 1 1) (evalPMInt W_KRON_P 1 1) = true := by decide +kernel
private theorem chk_pm_2_1 : snatEq (evalPHInt W_KRON_P 2 1) (evalPMInt W_KRON_P 2 1) = true := by decide +kernel
private theorem chk_pm_3_1 : snatEq (evalPHInt W_KRON_P 3 1) (evalPMInt W_KRON_P 3 1) = true := by decide +kernel
private theorem chk_pm_4_1 : snatEq (evalPHInt W_KRON_P 4 1) (evalPMInt W_KRON_P 4 1) = true := by decide +kernel
private theorem chk_pm_5_1 : snatEq (evalPHInt W_KRON_P 5 1) (evalPMInt W_KRON_P 5 1) = true := by decide +kernel
private theorem chk_pm_6_1 : snatEq (evalPHInt W_KRON_P 6 1) (evalPMInt W_KRON_P 6 1) = true := by decide +kernel
private theorem chk_pm_7_1 : snatEq (evalPHInt W_KRON_P 7 1) (evalPMInt W_KRON_P 7 1) = true := by decide +kernel
private theorem chk_pm_8_1 : snatEq (evalPHInt W_KRON_P 8 1) (evalPMInt W_KRON_P 8 1) = true := by decide +kernel
private theorem chk_pm_2_2 : snatEq (evalPHInt W_KRON_P 2 2) (evalPMInt W_KRON_P 2 2) = true := by decide +kernel
private theorem chk_pm_3_2 : snatEq (evalPHInt W_KRON_P 3 2) (evalPMInt W_KRON_P 3 2) = true := by decide +kernel
private theorem chk_pm_4_2 : snatEq (evalPHInt W_KRON_P 4 2) (evalPMInt W_KRON_P 4 2) = true := by decide +kernel
private theorem chk_pm_5_2 : snatEq (evalPHInt W_KRON_P 5 2) (evalPMInt W_KRON_P 5 2) = true := by decide +kernel
private theorem chk_pm_6_2 : snatEq (evalPHInt W_KRON_P 6 2) (evalPMInt W_KRON_P 6 2) = true := by decide +kernel
private theorem chk_pm_7_2 : snatEq (evalPHInt W_KRON_P 7 2) (evalPMInt W_KRON_P 7 2) = true := by decide +kernel
private theorem chk_pm_3_3 : snatEq (evalPHInt W_KRON_P 3 3) (evalPMInt W_KRON_P 3 3) = true := by decide +kernel
private theorem chk_pm_4_3 : snatEq (evalPHInt W_KRON_P 4 3) (evalPMInt W_KRON_P 4 3) = true := by decide +kernel
private theorem chk_pm_5_3 : snatEq (evalPHInt W_KRON_P 5 3) (evalPMInt W_KRON_P 5 3) = true := by decide +kernel
private theorem chk_pm_6_3 : snatEq (evalPHInt W_KRON_P 6 3) (evalPMInt W_KRON_P 6 3) = true := by decide +kernel
private theorem chk_pm_7_3 : snatEq (evalPHInt W_KRON_P 7 3) (evalPMInt W_KRON_P 7 3) = true := by decide +kernel
private theorem chk_pm_4_4 : snatEq (evalPHInt W_KRON_P 4 4) (evalPMInt W_KRON_P 4 4) = true := by decide +kernel
private theorem chk_pm_5_4 : snatEq (evalPHInt W_KRON_P 5 4) (evalPMInt W_KRON_P 5 4) = true := by decide +kernel
private theorem chk_pm_6_4 : snatEq (evalPHInt W_KRON_P 6 4) (evalPMInt W_KRON_P 6 4) = true := by decide +kernel
private theorem chk_pm_5_5 : snatEq (evalPHInt W_KRON_P 5 5) (evalPMInt W_KRON_P 5 5) = true := by decide +kernel
private theorem chk_pm_6_5 : snatEq (evalPHInt W_KRON_P 6 5) (evalPMInt W_KRON_P 6 5) = true := by decide +kernel

private theorem chk_gram_all (b c : Nat) (hcb : c ≤ b) (hbc : 2 * b + c ≤ 17) :
    snatEq (evalGramScaledInt W_KRON b c) (evalQHGramInt W_KRON b c) = true := by
  rcases c with _ | _ | _ | _ | _ | _ | c
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · exact chk_gram_0_0
    · exact chk_gram_1_0
    · exact chk_gram_2_0
    · exact chk_gram_3_0
    · exact chk_gram_4_0
    · exact chk_gram_5_0
    · exact chk_gram_6_0
    · exact chk_gram_7_0
    · exact chk_gram_8_0
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · exact chk_gram_1_1
    · exact chk_gram_2_1
    · exact chk_gram_3_1
    · exact chk_gram_4_1
    · exact chk_gram_5_1
    · exact chk_gram_6_1
    · exact chk_gram_7_1
    · exact chk_gram_8_1
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · exact chk_gram_2_2
    · exact chk_gram_3_2
    · exact chk_gram_4_2
    · exact chk_gram_5_2
    · exact chk_gram_6_2
    · exact chk_gram_7_2
    · omega
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · omega
    · exact chk_gram_3_3
    · exact chk_gram_4_3
    · exact chk_gram_5_3
    · exact chk_gram_6_3
    · exact chk_gram_7_3
    · omega
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · omega
    · omega
    · exact chk_gram_4_4
    · exact chk_gram_5_4
    · exact chk_gram_6_4
    · omega
    · omega
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact chk_gram_5_5
    · exact chk_gram_6_5
    · omega
    · omega
    · omega
  · omega

private theorem chk_pm_all (b c : Nat) (hcb : c ≤ b) (hbc : 2 * b + c ≤ 17) :
    snatEq (evalPHInt W_KRON_P b c) (evalPMInt W_KRON_P b c) = true := by
  rcases c with _ | _ | _ | _ | _ | _ | c
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · exact chk_pm_0_0
    · exact chk_pm_1_0
    · exact chk_pm_2_0
    · exact chk_pm_3_0
    · exact chk_pm_4_0
    · exact chk_pm_5_0
    · exact chk_pm_6_0
    · exact chk_pm_7_0
    · exact chk_pm_8_0
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · exact chk_pm_1_1
    · exact chk_pm_2_1
    · exact chk_pm_3_1
    · exact chk_pm_4_1
    · exact chk_pm_5_1
    · exact chk_pm_6_1
    · exact chk_pm_7_1
    · exact chk_pm_8_1
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · exact chk_pm_2_2
    · exact chk_pm_3_2
    · exact chk_pm_4_2
    · exact chk_pm_5_2
    · exact chk_pm_6_2
    · exact chk_pm_7_2
    · omega
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · omega
    · exact chk_pm_3_3
    · exact chk_pm_4_3
    · exact chk_pm_5_3
    · exact chk_pm_6_3
    · exact chk_pm_7_3
    · omega
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · omega
    · omega
    · exact chk_pm_4_4
    · exact chk_pm_5_4
    · exact chk_pm_6_4
    · omega
    · omega
    · omega
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | b
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact chk_pm_5_5
    · exact chk_pm_6_5
    · omega
    · omega
    · omega
  · omega

theorem evalGramScaled_eq_Q_herm_plain :
    ∀ z0 z1 z2 : ℝ, evalGramScaled z0 z1 z2 = Q_herm_plain z0 z1 z2 := by
  refine symm_even_poly3_eq_of_sorted_eval 17 evalGramScaled Q_herm_plain
    evalGramScaled_evenPoly3 Q_herm_plain_evenPoly3
    evalGramScaled_swap01 evalGramScaled_swap12
    Q_herm_plain_swap01 Q_herm_plain_swap12 ?_
  intro a b c hcb hba habc
  have hbc : 2 * b + c ≤ 17 := by omega
  have hb8 : b ≤ 8 := by omega
  have hc8 : c ≤ 8 := by omega
  have hpt : evalGramScaled (W_KRON : ℝ) (b : ℝ) (c : ℝ) = Q_herm_plain (W_KRON : ℝ) (b : ℝ) (c : ℝ) := by
    rw [← evalGramScaledInt_toReal, ← evalQHGramInt_toReal]
    exact snatEq_sound (chk_gram_all b c hcb hbc)
  exact kronecker_even_poly1_eq (evalGramScaled_evenL1 b c hb8 hc8) (evalHermListPlain_evenL1 b c hb8 hc8) hW_gram_bound hpt (a : ℝ)

theorem evalGramScaled_eq_Q_herm_scaled (z0 z1 z2 : ℝ) :
    evalGramScaled (Real.sqrt 2 * z0) (Real.sqrt 2 * z1) (Real.sqrt 2 * z2) = Q_herm_scaled z0 z1 z2 := by
  rw [evalGramScaled_eq_Q_herm_plain, Q_herm_plain_sqrt2]

theorem evalHerm3DHat_witness_nonneg (u : Fin 3 → ℝ) : 0 ≤ evalHerm3DHat witnessTerms u := by
  rw [evalHerm3DHat_witness_eq]
  have hQ : 0 ≤ Q_herm_scaled (Real.sqrt Real.pi * u 0) (Real.sqrt Real.pi * u 1) (Real.sqrt Real.pi * u 2) := by
    rw [← evalGramScaled_eq_Q_herm_scaled]; exact evalGramScaled_nonneg _ _ _
  have hS : (0 : ℝ) < (SCALE_Q : ℝ) := by unfold SCALE_Q; positivity
  exact mul_nonneg (div_nonneg hQ (le_of_lt hS)) (le_of_lt (Real.exp_pos _))

theorem P_herm_scaled_eq_P_monom_scaled :
    ∀ z0 z1 z2 : ℝ, P_herm_scaled z0 z1 z2 = P_monom_scaled z0 z1 z2 := by
  refine symm_even_poly3_eq_of_sorted_eval 17 P_herm_scaled P_monom_scaled
    P_herm_scaled_evenPoly3 P_monom_scaled_evenPoly3
    P_herm_scaled_swap01 P_herm_scaled_swap12
    P_monom_scaled_swap01 P_monom_scaled_swap12 ?_
  intro a b c hcb hba habc
  have hbc : 2 * b + c ≤ 17 := by omega
  have hb8 : b ≤ 8 := by omega
  have hc8 : c ≤ 8 := by omega
  have hpt : P_herm_scaled (W_KRON_P : ℝ) (b : ℝ) (c : ℝ) = P_monom_scaled (W_KRON_P : ℝ) (b : ℝ) (c : ℝ) := by
    rw [← evalPHInt_toReal, ← evalPMInt_toReal]
    exact snatEq_sound (chk_pm_all b c hcb hbc)
  exact kronecker_even_poly1_eq (evalHermList_evenL1 false b c hb8 hc8) (P_monom_scaled_evenL1 b c hb8 hc8) hW_pm_bound hpt (a : ℝ)

private theorem chk_f0 : snatEq (evalPMInt 0 0 0) (SNat.p 177388424648071157795552731442477834889854976) = true := by decide +kernel
private theorem chk_g0 : snatEq (evalQHInt 0 0 0) (SNat.p 267608942450984656235250806128679193477906432) = true := by decide +kernel

theorem evalHerm3D_witness_zero : evalHerm3D witnessTerms 0 = (177388424648071157795552731442477834889854976 : ℝ) := by
  rw [evalHerm3D_witness_eq, P_herm_scaled_eq_P_monom_scaled]
  have hz : ∀ i : Fin 3, (0 : Fin 3 → ℝ) i = 0 := fun _ => rfl
  simp only [hz, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.exp_zero, mul_one]
  have hf0 : P_monom_scaled (0 : ℝ) (0 : ℝ) (0 : ℝ) = (177388424648071157795552731442477834889854976 : ℝ) := by
    have h := snatEq_sound chk_f0; rw [evalPMInt_toReal] at h; simpa [SNat.toReal] using h
  rw [hf0]; unfold SCALE_Q; norm_num

theorem evalHerm3DHat_witness_zero : evalHerm3DHat witnessTerms 0 = (267608942450984656235250806128679193477906432 : ℝ) := by
  rw [evalHerm3DHat_witness_eq]
  have hz : ∀ i : Fin 3, (0 : Fin 3 → ℝ) i = 0 := fun _ => rfl
  simp only [hz, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.exp_zero, mul_one]
  have hg0 : Q_herm_scaled (0 : ℝ) (0 : ℝ) (0 : ℝ) = (267608942450984656235250806128679193477906432 : ℝ) := by
    have h := snatEq_sound chk_g0; rw [evalQHInt_toReal] at h; simpa [SNat.toReal] using h
  rw [hg0]; unfold SCALE_Q; norm_num

end Tet
