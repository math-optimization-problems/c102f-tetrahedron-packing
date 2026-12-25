module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Tet.CholeskyNat
public import Tet.GramCore
public import Tet.WitnessData

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Tet.CheckGram6


@[expose] public section

namespace Tet

open scoped BigOperators


def flatMonoms : List (SNat × Nat × Nat × Nat) :=
  monomOrbitData.flatMap fun (c, k1, k2, k3) =>
    (orbitTriples k1 k2 k3).map fun (a, b, k) => (c, a, b, k)

def filterDeg (deg : Nat) (ts : List (SNat × Nat × Nat × Nat)) : List (SNat × Nat × Nat × Nat) :=
  ts.filter fun (_, a, b, k) => Nat.beq (Nat.add (Nat.add a b) k) deg

lemma flatMonoms_deg17 : ∀ t ∈ flatMonoms, t.2.1 + t.2.2.1 + t.2.2.2 ≤ 17 := by
  have hdeg : checkOrbitDeg17 monomOrbitData = true := by decide +kernel
  intro t ht
  simp only [flatMonoms, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨⟨c, k1, k2, k3⟩, hmem, ⟨a, b, k⟩, horb, rfl⟩
  simp only [checkOrbitDeg17, List.all_eq_true, Nat.ble_eq, Nat.add_eq] at hdeg
  have h1 := hdeg (c, k1, k2, k3) hmem
  have h2 := orbitTriples_sum_eq k1 k2 k3 (a, b, k) horb
  dsimp only at h1 h2 ⊢; omega

lemma flatMonoms_eval_eq (z0 z1 z2 : ℝ) :
    (flatMonoms.map fun (c, a, b, k) => c.toReal * (z0 ^ 2) ^ a * (z1 ^ 2) ^ b * (z2 ^ 2) ^ k).sum =
      P_monom_scaled z0 z1 z2 := by
  have hgen : ∀ l : List (SNat × Nat × Nat × Nat),
      ((l.flatMap fun (c, k1, k2, k3) => (orbitTriples k1 k2 k3).map fun (a, b, k) => (c, a, b, k)).map
        fun (c, a, b, k) => c.toReal * (z0 ^ 2) ^ a * (z1 ^ 2) ^ b * (z2 ^ 2) ^ k).sum =
      evalMonomList l z0 z1 z2 := by
    intro l
    induction l with
    | nil => simp [evalMonomList]
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [List.flatMap_cons, List.map_append, List.sum_append, evalMonomList, ih]
      congr 1
      have horb : ∀ (o : List (Nat × Nat × Nat)),
          ((o.map fun (a, b, k) => (c, a, b, k)).map
            fun (c, a, b, k) => c.toReal * (z0 ^ 2) ^ a * (z1 ^ 2) ^ b * (z2 ^ 2) ^ k).sum =
          c.toReal * (o.map fun (a, b, k) => (z0 ^ 2) ^ a * (z1 ^ 2) ^ b * (z2 ^ 2) ^ k).sum := by
        intro o
        induction o with
        | nil => simp
        | cons x xs ihx =>
          rcases x with ⟨a, b, k⟩
          simp only [List.map_cons, List.sum_cons, ihx]; ring
      exact horb (orbitTriples k1 k2 k3)
  exact hgen monomOrbitData

def nextPascal : List Nat → List Nat
  | [] => []
  | [_] => [1]
  | a :: b :: rest => Nat.add a b :: nextPascal (b :: rest)

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => 1 :: nextPascal (pascalRow n)

lemma nextPascal_getD : ∀ (row : List Nat) (k : Nat),
    (nextPascal row).getD k 0 =
      if k + 1 < row.length then row.getD k 0 + row.getD (k + 1) 0
      else if k + 1 = row.length then 1 else 0
  | [], _ => by simp [nextPascal]
  | [_], 0 => by simp [nextPascal]
  | [_], _ + 1 => by simp [nextPascal]
  | a :: b :: rest, 0 => by simp [nextPascal, Nat.add_eq]
  | _ :: b :: rest, k + 1 => by
    simp only [nextPascal, List.getD_cons_succ, List.length_cons]
    rw [nextPascal_getD (b :: rest) k]
    simp only [List.length_cons, List.getD_cons_succ]
    split_ifs <;> omega

lemma pascalRow_spec : ∀ (n : Nat),
    (pascalRow n).length = n + 1 ∧ ∀ k, (pascalRow n).getD k 0 = Nat.choose n k
  | 0 => ⟨rfl, fun k => by cases k <;> simp [pascalRow]⟩
  | n + 1 => by
    have ih := pascalRow_spec n
    have hnext_len : ∀ row : List Nat, row ≠ [] → (nextPascal row).length = row.length := by
      intro row
      induction row with
      | nil => intro h; exact absurd rfl h
      | cons _ rest ihr =>
        intro _
        cases rest with
        | nil => rfl
        | cons b bs => simp [nextPascal, ihr (List.cons_ne_nil b bs)]
    have hne : pascalRow n ≠ [] := by intro h; rw [h] at ih; simp at ih
    refine ⟨by simp [pascalRow, hnext_len _ hne, ih.1], fun k => ?_⟩
    cases k with
    | zero => simp [pascalRow]
    | succ k' =>
      simp only [pascalRow, List.getD_cons_succ]
      rw [nextPascal_getD, ih.1, ih.2 k', ih.2 (k' + 1)]
      split_ifs with h1 h2
      · exact (Nat.choose_succ_succ n k').symm
      · have hkn : k' = n := by omega
        subst hkn; simp
      · have hgt : n + 1 < k' + 1 := by omega
        exact (Nat.choose_eq_zero_of_lt hgt).symm

def pascalTbl35 : List (List Nat) := [
  [1],
  [1, 1],
  [1, 2, 1],
  [1, 3, 3, 1],
  [1, 4, 6, 4, 1],
  [1, 5, 10, 10, 5, 1],
  [1, 6, 15, 20, 15, 6, 1],
  [1, 7, 21, 35, 35, 21, 7, 1],
  [1, 8, 28, 56, 70, 56, 28, 8, 1],
  [1, 9, 36, 84, 126, 126, 84, 36, 9, 1],
  [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1],
  [1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1],
  [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1],
  [1, 13, 78, 286, 715, 1287, 1716, 1716, 1287, 715, 286, 78, 13, 1],
  [1, 14, 91, 364, 1001, 2002, 3003, 3432, 3003, 2002, 1001, 364, 91, 14, 1],
  [1, 15, 105, 455, 1365, 3003, 5005, 6435, 6435, 5005, 3003, 1365, 455, 105, 15, 1],
  [1, 16, 120, 560, 1820, 4368, 8008, 11440, 12870, 11440, 8008, 4368, 1820, 560, 120, 16, 1],
  [1, 17, 136, 680, 2380, 6188, 12376, 19448, 24310, 24310, 19448, 12376, 6188, 2380, 680, 136, 17, 1],
  [1, 18, 153, 816, 3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824, 18564, 8568, 3060, 816, 153, 18, 1],
  [1, 19, 171, 969, 3876, 11628, 27132, 50388, 75582, 92378, 92378, 75582, 50388, 27132, 11628, 3876, 969, 171, 19, 1],
  [1, 20, 190, 1140, 4845, 15504, 38760, 77520, 125970, 167960, 184756, 167960, 125970, 77520, 38760, 15504, 4845, 1140, 190, 20, 1],
  [1, 21, 210, 1330, 5985, 20349, 54264, 116280, 203490, 293930, 352716, 352716, 293930, 203490, 116280, 54264, 20349, 5985, 1330, 210, 21, 1],
  [1, 22, 231, 1540, 7315, 26334, 74613, 170544, 319770, 497420, 646646, 705432, 646646, 497420, 319770, 170544, 74613, 26334, 7315, 1540, 231, 22, 1],
  [1, 23, 253, 1771, 8855, 33649, 100947, 245157, 490314, 817190, 1144066, 1352078, 1352078, 1144066, 817190, 490314, 245157, 100947, 33649, 8855, 1771, 253, 23, 1],
  [1, 24, 276, 2024, 10626, 42504, 134596, 346104, 735471, 1307504, 1961256, 2496144, 2704156, 2496144, 1961256, 1307504, 735471, 346104, 134596, 42504, 10626, 2024, 276, 24, 1],
  [1, 25, 300, 2300, 12650, 53130, 177100, 480700, 1081575, 2042975, 3268760, 4457400, 5200300, 5200300, 4457400, 3268760, 2042975, 1081575, 480700, 177100, 53130, 12650, 2300, 300, 25, 1],
  [1, 26, 325, 2600, 14950, 65780, 230230, 657800, 1562275, 3124550, 5311735, 7726160, 9657700, 10400600, 9657700, 7726160, 5311735, 3124550, 1562275, 657800, 230230, 65780, 14950, 2600, 325, 26, 1],
  [1, 27, 351, 2925, 17550, 80730, 296010, 888030, 2220075, 4686825, 8436285, 13037895, 17383860, 20058300, 20058300, 17383860, 13037895, 8436285, 4686825, 2220075, 888030, 296010, 80730, 17550, 2925, 351, 27, 1],
  [1, 28, 378, 3276, 20475, 98280, 376740, 1184040, 3108105, 6906900, 13123110, 21474180, 30421755, 37442160, 40116600, 37442160, 30421755, 21474180, 13123110, 6906900, 3108105, 1184040, 376740, 98280, 20475, 3276, 378, 28, 1],
  [1, 29, 406, 3654, 23751, 118755, 475020, 1560780, 4292145, 10015005, 20030010, 34597290, 51895935, 67863915, 77558760, 77558760, 67863915, 51895935, 34597290, 20030010, 10015005, 4292145, 1560780, 475020, 118755, 23751, 3654, 406, 29, 1],
  [1, 30, 435, 4060, 27405, 142506, 593775, 2035800, 5852925, 14307150, 30045015, 54627300, 86493225, 119759850, 145422675, 155117520, 145422675, 119759850, 86493225, 54627300, 30045015, 14307150, 5852925, 2035800, 593775, 142506, 27405, 4060, 435, 30, 1],
  [1, 31, 465, 4495, 31465, 169911, 736281, 2629575, 7888725, 20160075, 44352165, 84672315, 141120525, 206253075, 265182525, 300540195, 300540195, 265182525, 206253075, 141120525, 84672315, 44352165, 20160075, 7888725, 2629575, 736281, 169911, 31465, 4495, 465, 31, 1],
  [1, 32, 496, 4960, 35960, 201376, 906192, 3365856, 10518300, 28048800, 64512240, 129024480, 225792840, 347373600, 471435600, 565722720, 601080390, 565722720, 471435600, 347373600, 225792840, 129024480, 64512240, 28048800, 10518300, 3365856, 906192, 201376, 35960, 4960, 496, 32, 1],
  [1, 33, 528, 5456, 40920, 237336, 1107568, 4272048, 13884156, 38567100, 92561040, 193536720, 354817320, 573166440, 818809200, 1037158320, 1166803110, 1166803110, 1037158320, 818809200, 573166440, 354817320, 193536720, 92561040, 38567100, 13884156, 4272048, 1107568, 237336, 40920, 5456, 528, 33, 1],
  [1, 34, 561, 5984, 46376, 278256, 1344904, 5379616, 18156204, 52451256, 131128140, 286097760, 548354040, 927983760, 1391975640, 1855967520, 2203961430, 2333606220, 2203961430, 1855967520, 1391975640, 927983760, 548354040, 286097760, 131128140, 52451256, 18156204, 5379616, 1344904, 278256, 46376, 5984, 561, 34, 1]
]

private theorem pascalTbl35_eq : pascalTbl35 = (List.range 35).map pascalRow := by decide +kernel

def choose34 (n k : Nat) : Nat := (pascalTbl35.getD n []).getD k 0

lemma choose34_eq_choose (n k : Nat) (hn : n ≤ 34) : choose34 n k = Nat.choose n k := by
  unfold choose34
  rw [pascalTbl35_eq, List.getD_eq_getElem?_getD (l := List.map pascalRow (List.range 35)),
      List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some]
  exact (pascalRow_spec n).2 k

def pow2Tbl35 : List Nat := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 4294967296, 8589934592, 17179869184]
def pow3Tbl35 : List Nat := [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441, 1594323, 4782969, 14348907, 43046721, 129140163, 387420489, 1162261467, 3486784401, 10460353203, 31381059609, 94143178827, 282429536481, 847288609443, 2541865828329, 7625597484987, 22876792454961, 68630377364883, 205891132094649, 617673396283947, 1853020188851841, 5559060566555523, 16677181699666569]
def pow4Tbl35 : List Nat := [1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304, 16777216, 67108864, 268435456, 1073741824, 4294967296, 17179869184, 68719476736, 274877906944, 1099511627776, 4398046511104, 17592186044416, 70368744177664, 281474976710656, 1125899906842624, 4503599627370496, 18014398509481984, 72057594037927936, 288230376151711744, 1152921504606846976, 4611686018427387904, 18446744073709551616, 73786976294838206464, 295147905179352825856]
def pow6Tbl35 : List Nat := [1, 6, 36, 216, 1296, 7776, 46656, 279936, 1679616, 10077696, 60466176, 362797056, 2176782336, 13060694016, 78364164096, 470184984576, 2821109907456, 16926659444736, 101559956668416, 609359740010496, 3656158440062976, 21936950640377856, 131621703842267136, 789730223053602816, 4738381338321616896, 28430288029929701376, 170581728179578208256, 1023490369077469249536, 6140942214464815497216, 36845653286788892983296, 221073919720733357899776, 1326443518324400147398656, 7958661109946400884391936, 47751966659678405306351616, 286511799958070431838109696]
def pow7Tbl35 : List Nat := [1, 7, 49, 343, 2401, 16807, 117649, 823543, 5764801, 40353607, 282475249, 1977326743, 13841287201, 96889010407, 678223072849, 4747561509943, 33232930569601, 232630513987207, 1628413597910449, 11398895185373143, 79792266297612001, 558545864083284007, 3909821048582988049, 27368747340080916343, 191581231380566414401, 1341068619663964900807, 9387480337647754305649, 65712362363534280139543, 459986536544739960976801, 3219905755813179726837607, 22539340290692258087863249, 157775382034845806615042743, 1104427674243920646305299201, 7730993719707444524137094407, 54116956037952111668959660849]
def pow20Tbl35 : List Nat := [1, 20, 400, 8000, 160000, 3200000, 64000000, 1280000000, 25600000000, 512000000000, 10240000000000, 204800000000000, 4096000000000000, 81920000000000000, 1638400000000000000, 32768000000000000000, 655360000000000000000, 13107200000000000000000, 262144000000000000000000, 5242880000000000000000000, 104857600000000000000000000, 2097152000000000000000000000, 41943040000000000000000000000, 838860800000000000000000000000, 16777216000000000000000000000000, 335544320000000000000000000000000, 6710886400000000000000000000000000, 134217728000000000000000000000000000, 2684354560000000000000000000000000000, 53687091200000000000000000000000000000, 1073741824000000000000000000000000000000, 21474836480000000000000000000000000000000, 429496729600000000000000000000000000000000, 8589934592000000000000000000000000000000000, 171798691840000000000000000000000000000000000]

private lemma powTbl35_eq (b : Nat) (tbl : List Nat) (h : tbl = (List.range 35).map (fun k => b ^ k))
    (k : Nat) (hk : k ≤ 34) : tbl.getD k 0 = b ^ k := by
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega), Option.map_some, Option.getD_some]

private theorem pow2Tbl35_list : pow2Tbl35 = (List.range 35).map (fun k => 2 ^ k) := by decide +kernel
private theorem pow3Tbl35_list : pow3Tbl35 = (List.range 35).map (fun k => 3 ^ k) := by decide +kernel
private theorem pow4Tbl35_list : pow4Tbl35 = (List.range 35).map (fun k => 4 ^ k) := by decide +kernel
private theorem pow6Tbl35_list : pow6Tbl35 = (List.range 35).map (fun k => 6 ^ k) := by decide +kernel
private theorem pow7Tbl35_list : pow7Tbl35 = (List.range 35).map (fun k => 7 ^ k) := by decide +kernel
private theorem pow20Tbl35_list : pow20Tbl35 = (List.range 35).map (fun k => 20 ^ k) := by decide +kernel

lemma pow2Tbl35_getD (k : Nat) (hk : k ≤ 34) : pow2Tbl35.getD k 0 = 2 ^ k := powTbl35_eq 2 _ pow2Tbl35_list k hk
lemma pow3Tbl35_getD (k : Nat) (hk : k ≤ 34) : pow3Tbl35.getD k 0 = 3 ^ k := powTbl35_eq 3 _ pow3Tbl35_list k hk
lemma pow4Tbl35_getD (k : Nat) (hk : k ≤ 34) : pow4Tbl35.getD k 0 = 4 ^ k := powTbl35_eq 4 _ pow4Tbl35_list k hk
lemma pow6Tbl35_getD (k : Nat) (hk : k ≤ 34) : pow6Tbl35.getD k 0 = 6 ^ k := powTbl35_eq 6 _ pow6Tbl35_list k hk
lemma pow7Tbl35_getD (k : Nat) (hk : k ≤ 34) : pow7Tbl35.getD k 0 = 7 ^ k := powTbl35_eq 7 _ pow7Tbl35_list k hk
lemma pow20Tbl35_getD (k : Nat) (hk : k ≤ 34) : pow20Tbl35.getD k 0 = 20 ^ k := powTbl35_eq 20 _ pow20Tbl35_list k hk


private lemma sum_range_shift_ind (a k N : Nat) (hN : a + k < N) (f : Nat → ℝ) :
    (∑ q ∈ Finset.range (k + 1), f (a + q)) =
      ∑ m ∈ Finset.range N, if a ≤ m ∧ m ≤ a + k then f m else 0 := by
  have h1 : (∑ m ∈ Finset.range N, if a ≤ m ∧ m ≤ a + k then f m else 0) =
      ∑ m ∈ Finset.Ico a (a + k + 1), f m := by
    rw [← Finset.sum_subset (show Finset.Ico a (a + k + 1) ⊆ Finset.range N by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_Ico] at hx
      have : a ≤ x ∧ x ≤ a + k := by omega
      simp [this]
    · intro x _ hnm
      simp only [Finset.mem_Ico] at hnm
      have : ¬(a ≤ x ∧ x ≤ a + k) := by omega
      simp [this]
  rw [h1]
  refine Finset.sum_bij (fun q _ => a + q) ?_ ?_ ?_ ?_
  · intro q hq; simp only [Finset.mem_range, Finset.mem_Ico] at hq ⊢; omega
  · intro q1 _ q2 _ heq; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm
    exact ⟨m - a, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private lemma sum_tri_comm (N : Nat) (f : Nat → Nat → ℝ) :
    (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i), f i j) =
      ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1 - j), f i j := by
  let g : Nat → Nat → ℝ := fun i j => if i + j ≤ N then f i j else 0
  have hL : (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i), f i j) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), g i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 - i ≤ N + 1))]
    · refine Finset.sum_congr rfl fun j hj => by simp [g, show i + j ≤ N by have := Finset.mem_range.mp hj; omega]
    · intro j _ hnm; simp [g, show ¬(i + j ≤ N) by intro h; exact hnm (Finset.mem_range.mpr (by omega))]
  have hR : (∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1 - j), f i j) =
      ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1), g i j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 - j ≤ N + 1))]
    · refine Finset.sum_congr rfl fun i hi => by simp [g, show i + j ≤ N by have := Finset.mem_range.mp hi; omega]
    · intro i _ hnm; simp [g, show ¬(i + j ≤ N) by intro h; exact hnm (Finset.mem_range.mpr (by omega))]
  rw [hL, hR, Finset.sum_comm]

def snatLoop (body : Nat → SNat) : Nat → Nat → SNat → SNat
  | 0, _, acc => acc
  | cnt + 1, start, acc => snatLoop body cnt (Nat.add start 1) (snatAdd acc (body start))

private lemma snatLoop_toReal (body : Nat → SNat) :
    ∀ (cnt start : Nat) (acc : SNat),
      (snatLoop body cnt start acc).toReal =
      acc.toReal + ∑ i ∈ Finset.range cnt, (body (start + i)).toReal
  | 0, _, acc => by simp [snatLoop]
  | cnt + 1, start, acc => by
    simp only [snatLoop, Nat.add_eq]
    rw [snatLoop_toReal body cnt (start + 1) (snatAdd acc (body start)), snatAdd_toReal, Finset.sum_range_succ']
    have hsh : ∀ i ∈ Finset.range cnt, (body (start + 1 + i)).toReal = (body (start + (i + 1))).toReal :=
      fun i _ => by congr 2; omega
    rw [Finset.sum_congr rfl hsh, Nat.add_zero]; ring

private lemma snat_p0_toReal : (SNat.p 0).toReal = 0 := by simp [SNat.toReal]

def getTri (A : List (List SNat)) (i j : Nat) : SNat :=
  (A.getD i []).getD j (.p 0)

def isNegSNat : SNat → Bool
  | .m (.succ _) => true
  | _ => false

lemma isNegSNat_sound (x : SNat) (h : isNegSNat x = true) : x.toReal ≤ -1 := by
  cases x with
  | p _ => simp [isNegSNat] at h
  | m n =>
    cases n with
    | zero => simp [isNegSNat] at h
    | succ k =>
      simp only [SNat.toReal, Nat.cast_succ]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith

def snatEqC2 (a b : SNat) : Bool :=
  match snatAdd a (snatNeg b) with
  | .p 0 => true
  | .m 0 => true
  | _ => false

lemma snatEqC2_sound (a b : SNat) (h : snatEqC2 a b = true) : a.toReal = b.toReal := by
  unfold snatEqC2 at h
  have hsub : (snatAdd a (snatNeg b)).toReal = a.toReal - b.toReal := by
    rw [snatAdd_toReal, snatNeg_toReal]; ring
  cases hval : snatAdd a (snatNeg b) with
  | p n =>
    rw [hval] at h
    cases n with
    | zero =>
      rw [hval, snat_p0_toReal] at hsub
      linarith
    | succ _ => simp at h
  | m n =>
    rw [hval] at h
    cases n with
    | zero =>
      have hm0 : (SNat.m 0).toReal = 0 := by simp [SNat.toReal]
      rw [hval, hm0] at hsub
      linarith
    | succ _ => simp at h

private lemma snatEqC2_refl (a : SNat) : snatEqC2 a a = true := by
  unfold snatEqC2
  cases hval : snatAdd a (snatNeg a) with
  | p n =>
    have hsub : (snatAdd a (snatNeg a)).toReal = 0 := by rw [snatAdd_toReal, snatNeg_toReal]; ring
    rw [hval] at hsub
    simp only [SNat.toReal, Nat.cast_eq_zero] at hsub
    rw [hsub]
    rfl
  | m n =>
    have hsub : (snatAdd a (snatNeg a)).toReal = 0 := by rw [snatAdd_toReal, snatNeg_toReal]; ring
    rw [hval] at hsub
    simp only [SNat.toReal, neg_eq_zero, Nat.cast_eq_zero] at hsub
    rw [hsub]
    rfl


def sumH (d j0 j2 : Nat) (ts : List (SNat × Nat × Nat × Nat)) : SNat :=
  let rec go : List (SNat × Nat × Nat × Nat) → SNat → SNat
    | [], acc => acc
    | (c, a, b, k) :: rest, acc =>
      let deg := Nat.add (Nat.add a b) k
      if Nat.beq deg d then
        let a2 := Nat.mul 2 a
        let ab2 := Nat.mul 2 (Nat.add a b)
        let j1 := Nat.sub (Nat.sub (Nat.mul 2 d) j0) j2
        if Nat.ble j2 a2 && Nat.ble j1 (Nat.sub ab2 j2) then
          let w := Nat.mul (Nat.mul (pow7Tbl35.getD (Nat.mul 2 d) 0) (pow20Tbl35.getD (Nat.sub 34 (Nat.mul 2 d)) 0))
                           (Nat.mul (choose34 a2 j2) (choose34 (Nat.sub ab2 j2) j1))
          go rest (snatAdd acc (snatScaleN w c))
        else go rest acc
      else go rest acc
  go ts (.p 0)

def checkHSliceWith (d : Nat) (tsDeg : List (SNat × Nat × Nat × Nat)) (Hd : List (List SNat)) : Bool :=
  let d2 := Nat.mul 2 d
  (List.range (Nat.add d2 1)).all fun j0 =>
    (List.range (Nat.add (Nat.sub d2 j0) 1)).all fun j2 =>
      snatEqC2 (sumH d j0 j2 tsDeg) (getTri Hd j0 j2)

def checkHSlice (d : Nat) (Hd : List (List SNat)) : Bool :=
  let d2 := Nat.mul 2 d
  (List.range (Nat.add d2 1)).all fun j0 =>
    (List.range (Nat.add (Nat.sub d2 j0) 1)).all fun j2 =>
      snatEqC2 (sumH d j0 j2 flatMonoms) (getTri Hd j0 j2)

private lemma sumH_go_filterDeg (d j0 j2 : Nat) :
    ∀ (ts : List (SNat × Nat × Nat × Nat)) (acc : SNat),
      sumH.go d j0 j2 (filterDeg d ts) acc = sumH.go d j0 j2 ts acc
  | [], _ => rfl
  | (c, a, b, k) :: rest, acc => by
    simp only [filterDeg, List.filter_cons, sumH.go]
    cases hb : Nat.beq (Nat.add (Nat.add a b) k) d with
    | true =>
      simp only [↓reduceIte, sumH.go, hb]
      split_ifs <;> exact sumH_go_filterDeg d j0 j2 rest _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact sumH_go_filterDeg d j0 j2 rest acc

lemma checkHSlice_of_filtered (d : Nat) (tsDeg : List (SNat × Nat × Nat × Nat)) (Hd : List (List SNat))
    (hfilt : filterDeg d flatMonoms = tsDeg) (hok : checkHSliceWith d tsDeg Hd = true) :
    checkHSlice d Hd = true := by
  have heq : ∀ j0 j2, sumH d j0 j2 flatMonoms = sumH d j0 j2 tsDeg := by
    intro j0 j2; rw [← hfilt]; unfold sumH; exact (sumH_go_filterDeg d j0 j2 flatMonoms (.p 0)).symm
  simpa only [checkHSlice, checkHSliceWith, heq] using hok

private lemma sumH_go_toReal (d j0 j2 : Nat) (hd : d ≤ 17) (hj : j0 + j2 ≤ 2 * d) :
    ∀ (ts : List (SNat × Nat × Nat × Nat)) (acc : SNat),
      (sumH.go d j0 j2 ts acc).toReal = acc.toReal +
        (ts.map fun (c, a, b, k) =>
          if a + b + k = d ∧ j2 ≤ 2 * a ∧ (2 * d - j0 - j2) ≤ 2 * (a + b) - j2 then
            c.toReal * ((7 : ℝ) ^ (2 * d) * (20 : ℝ) ^ (34 - 2 * d)) *
              ((Nat.choose (2 * a) j2 : Nat) : ℝ) *
              ((Nat.choose (2 * (a + b) - j2) (2 * d - j0 - j2) : Nat) : ℝ)
          else 0).sum
  | [], acc => by simp [sumH.go]
  | (c, a, b, k) :: rest, acc => by
    simp only [sumH.go, List.map_cons, List.sum_cons, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    by_cases hdeg : a + b + k = d
    · have hbeq : Nat.beq (a + b + k) d = true := Nat.beq_eq.mpr hdeg
      simp only [hbeq, ↓reduceIte]
      by_cases hcond : j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2
      · have hb1 : Nat.ble j2 (2 * a) = true := Nat.ble_eq.mpr hcond.1
        have hb2 : Nat.ble (2 * d - j0 - j2) (2 * (a + b) - j2) = true := Nat.ble_eq.mpr hcond.2
        simp only [hb1, hb2, Bool.and_self, ↓reduceIte]
        rw [sumH_go_toReal d j0 j2 hd hj rest, snatAdd_toReal, snatScaleN_toReal]
        rw [pow7Tbl35_getD (2 * d) (by omega), pow20Tbl35_getD (34 - 2 * d) (by omega),
            choose34_eq_choose (2 * a) j2 (by omega), choose34_eq_choose (2 * (a + b) - j2) _ (by omega)]
        simp only [hdeg, hcond.1, hcond.2, and_self, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      · have hbf : (Nat.ble j2 (2 * a) && Nat.ble (2 * d - j0 - j2) (2 * (a + b) - j2)) = false := by
          cases h1 : Nat.ble j2 (2 * a) <;> cases h2 : Nat.ble (2 * d - j0 - j2) (2 * (a + b) - j2) <;> simp
          exact hcond ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hnc : ¬(a + b + k = d ∧ j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2) := fun h => hcond ⟨h.2.1, h.2.2⟩
        simp only [hnc, ↓reduceIte, zero_add]
        exact sumH_go_toReal d j0 j2 hd hj rest acc
    · have hbf : Nat.beq (a + b + k) d = false := by
        cases hc : Nat.beq (a + b + k) d
        · rfl
        · exact absurd (Nat.beq_eq.mp hc) hdeg
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hnc : ¬(a + b + k = d ∧ j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2) := fun h => hdeg h.1
      simp only [hnc, ↓reduceIte, zero_add]
      exact sumH_go_toReal d j0 j2 hd hj rest acc

private lemma expand_ABC_monom (a b k : Nat) (A B C : ℝ) :
    (A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k) =
      ∑ j0 ∈ Finset.range (2 * (a + b + k) + 1),
        ∑ j2 ∈ Finset.range (2 * (a + b + k) + 1 - j0),
          (if j2 ≤ 2 * a ∧ 2 * (a + b + k) - j0 - j2 ≤ 2 * (a + b) - j2 then
            ((Nat.choose (2 * a) j2 : Nat) : ℝ) *
            ((Nat.choose (2 * (a + b) - j2) (2 * (a + b + k) - j0 - j2) : Nat) : ℝ)
          else 0) * A ^ j0 * B ^ (2 * (a + b + k) - j0 - j2) * C ^ j2 := by
  set d := a + b + k
  have h1 : (A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k) =
      ∑ j2 ∈ Finset.range (2 * a + 1),
        ((Nat.choose (2 * a) j2 : Nat) : ℝ) * C ^ j2 * ((A + B) ^ (2 * (a + b) - j2) * A ^ (2 * k)) := by
    rw [show A + B + C = C + (A + B) by ring, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j2 hj2 => ?_
    have hj2' : j2 ≤ 2 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
    have hexp : 2 * a - j2 + 2 * b = 2 * (a + b) - j2 := by omega
    rw [show C ^ j2 * (A + B) ^ (2 * a - j2) * ↑(Nat.choose (2 * a) j2) * (A + B) ^ (2 * b) * A ^ (2 * k) =
        ↑(Nat.choose (2 * a) j2) * C ^ j2 * (((A + B) ^ (2 * a - j2) * (A + B) ^ (2 * b)) * A ^ (2 * k)) by ring]
    rw [← pow_add, hexp]
  have h2 : ∀ j2 ∈ Finset.range (2 * a + 1),
      ((Nat.choose (2 * a) j2 : Nat) : ℝ) * C ^ j2 * ((A + B) ^ (2 * (a + b) - j2) * A ^ (2 * k)) =
      ∑ j1 ∈ Finset.range (2 * (a + b) - j2 + 1),
        ((Nat.choose (2 * a) j2 : Nat) : ℝ) * ((Nat.choose (2 * (a + b) - j2) j1 : Nat) : ℝ) *
          A ^ (2 * d - j1 - j2) * B ^ j1 * C ^ j2 := by
    intro j2 hj2
    have hj2' : j2 ≤ 2 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
    rw [show A + B = B + A by ring, add_pow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j1 hj1 => ?_
    have hj1' : j1 ≤ 2 * (a + b) - j2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
    have hexp : 2 * (a + b) - j2 - j1 + 2 * k = 2 * d - j1 - j2 := by omega
    rw [show ↑(Nat.choose (2 * a) j2) * C ^ j2 * (B ^ j1 * A ^ (2 * (a + b) - j2 - j1) * ↑(Nat.choose (2 * (a + b) - j2) j1) * A ^ (2 * k)) =
        ↑(Nat.choose (2 * a) j2) * ↑(Nat.choose (2 * (a + b) - j2) j1) * (A ^ (2 * (a + b) - j2 - j1) * A ^ (2 * k)) * B ^ j1 * C ^ j2 by ring]
    rw [← pow_add, hexp]
  rw [h1, Finset.sum_congr rfl h2]
  rw [sum_tri_comm (2 * d) (fun j0 j2 =>
    (if j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2 then
      ((Nat.choose (2 * a) j2 : Nat) : ℝ) * ((Nat.choose (2 * (a + b) - j2) (2 * d - j0 - j2) : Nat) : ℝ)
    else 0) * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2)]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * a + 1 ≤ 2 * d + 1))]
  · refine Finset.sum_congr rfl fun j2 hj2 => ?_
    have hj2' : j2 ≤ 2 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
    symm
    rw [← Finset.sum_range_reflect (fun j0 =>
      (if j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2 then
        ((Nat.choose (2 * a) j2 : Nat) : ℝ) * ((Nat.choose (2 * (a + b) - j2) (2 * d - j0 - j2) : Nat) : ℝ)
      else 0) * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2) (2 * d + 1 - j2)]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * (a + b) - j2 + 1 ≤ 2 * d + 1 - j2))]
    · refine Finset.sum_congr rfl fun j1 hj1 => ?_
      have hj1' : j1 ≤ 2 * (a + b) - j2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
      have h1' : 2 * d + 1 - j2 - 1 - j1 = 2 * d - j1 - j2 := by omega
      have h2' : 2 * d - (2 * d - j1 - j2) - j2 = j1 := by omega
      rw [h1', h2']
      simp only [hj2', hj1', and_self, ↓reduceIte]
    · intro j1 hj1 hnm
      have hj1_le : j1 ≤ 2 * d - j2 := by have := Finset.mem_range.mp hj1; omega
      have hj1_gt : 2 * (a + b) - j2 < j1 := by by_contra hle; exact hnm (Finset.mem_range.mpr (by omega))
      have h1' : 2 * d + 1 - j2 - 1 - j1 = 2 * d - j1 - j2 := by omega
      have h2' : 2 * d - (2 * d - j1 - j2) - j2 = j1 := by omega
      rw [h1', h2']
      have hnc : ¬(j2 ≤ 2 * a ∧ j1 ≤ 2 * (a + b) - j2) := by omega
      simp only [hnc, ↓reduceIte]; ring
  · intro j2 _ hnm
    have hgt : 2 * a < j2 := by by_contra hle; exact hnm (Finset.mem_range.mpr (by omega))
    refine Finset.sum_eq_zero fun j0 _ => ?_
    have hnc : ¬(j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2) := by omega
    simp only [hnc, ↓reduceIte]; ring

theorem stage1_H_sound (H : List (List (List SNat))) (hH : ∀ d ∈ Finset.range 18, checkHSlice d (H.getD d []) = true)
    (A B C W l2 : ℝ) (hWl2 : W + l2 = 1) :
    ∑ d ∈ Finset.range 18, (W + l2) ^ (34 - 2 * d) *
      ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
        (getTri (H.getD d []) j0 j2).toReal * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2 =
    (flatMonoms.map fun (c, a, b, k) =>
      c.toReal * (7 : ℝ) ^ (2 * (a + b + k)) * (20 : ℝ) ^ (34 - 2 * (a + b + k)) *
        ((A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k))).sum := by
  have hget : ∀ d ∈ Finset.range 18, ∀ j0 ∈ Finset.range (2 * d + 1), ∀ j2 ∈ Finset.range (2 * d + 1 - j0),
      (getTri (H.getD d []) j0 j2).toReal = (sumH d j0 j2 flatMonoms).toReal := by
    intro d hd j0 hj0 j2 hj2
    have hchk := hH d hd
    simp only [checkHSlice, List.all_eq_true, List.mem_range, Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at hchk
    have hj0' : j0 < 2 * d + 1 := Finset.mem_range.mp hj0
    have hj2' : j2 < 2 * d - j0 + 1 := by have := Finset.mem_range.mp hj2; omega
    exact (snatEqC2_sound _ _ (hchk j0 hj0' j2 hj2')).symm
  have hLHS :
      (∑ d ∈ Finset.range 18, (W + l2) ^ (34 - 2 * d) *
        ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
          (getTri (H.getD d []) j0 j2).toReal * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2) =
      ∑ d ∈ Finset.range 18, ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
        (sumH d j0 j2 flatMonoms).toReal * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hWl2, one_pow, one_mul]
    refine Finset.sum_congr rfl fun j0 hj0 => Finset.sum_congr rfl fun j2 hj2 => ?_
    rw [hget d hd j0 hj0 j2 hj2]
  rw [hLHS]
  let termH : Nat → Nat → Nat → (SNat × Nat × Nat × Nat) → ℝ := fun d j0 j2 t =>
    if t.2.1 + t.2.2.1 + t.2.2.2 = d ∧ j2 ≤ 2 * t.2.1 ∧ 2 * d - j0 - j2 ≤ 2 * (t.2.1 + t.2.2.1) - j2 then
      t.1.toReal * ((7 : ℝ) ^ (2 * d) * (20 : ℝ) ^ (34 - 2 * d)) *
        ((Nat.choose (2 * t.2.1) j2 : Nat) : ℝ) *
        ((Nat.choose (2 * (t.2.1 + t.2.2.1) - j2) (2 * d - j0 - j2) : Nat) : ℝ)
    else 0
  have hsumH_eq : ∀ (ts : List (SNat × Nat × Nat × Nat)) (d j0 j2 : Nat),
      d < 18 → j0 + j2 ≤ 2 * d → (sumH d j0 j2 ts).toReal = (ts.map (termH d j0 j2)).sum := by
    intro ts d j0 j2 hd hj
    unfold sumH
    rw [sumH_go_toReal d j0 j2 (by omega) hj ts (.p 0), snat_p0_toReal, zero_add]
  have hlist : ∀ (ts : List (SNat × Nat × Nat × Nat)), (∀ t ∈ ts, t.2.1 + t.2.2.1 + t.2.2.2 ≤ 17) →
      (∑ d ∈ Finset.range 18, ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
        (ts.map (termH d j0 j2)).sum * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2) =
      (ts.map fun (c, a, b, k) =>
        c.toReal * (7 : ℝ) ^ (2 * (a + b + k)) * (20 : ℝ) ^ (34 - 2 * (a + b + k)) *
          ((A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k))).sum := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t rest ih =>
      rcases t with ⟨c, a, b, k⟩
      have habk : a + b + k ≤ 17 := hts (c, a, b, k) List.mem_cons_self
      rw [List.map_cons, List.sum_cons, ← ih (fun s hs => hts s (List.mem_cons_of_mem _ hs))]
      have hsplit : ∀ d ∈ Finset.range 18, ∀ j0 ∈ Finset.range (2 * d + 1), ∀ j2 ∈ Finset.range (2 * d + 1 - j0),
          (((c, a, b, k) :: rest).map (termH d j0 j2)).sum * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2 =
          (termH d j0 j2 (c, a, b, k) * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2) +
          ((rest.map (termH d j0 j2)).sum * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2) := by
        intro d _ j0 _ j2 _
        rw [List.map_cons, List.sum_cons]; ring
      rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun j0 hj0 =>
          Finset.sum_congr rfl fun j2 hj2 => hsplit d hd j0 hj0 j2 hj2]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (a + b + k)]
      · rw [expand_ABC_monom a b k A B C, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        simp only [termH]
        by_cases h2 : j2 ≤ 2 * a ∧ 2 * (a + b + k) - j0 - j2 ≤ 2 * (a + b) - j2
        · have h1 : a + b + k = a + b + k ∧ j2 ≤ 2 * a ∧ 2 * (a + b + k) - j0 - j2 ≤ 2 * (a + b) - j2 := ⟨rfl, h2.1, h2.2⟩
          simp only [h1, and_self, ↓reduceIte]; ring
        · split_ifs <;> first | (exfalso; tauto) | ring
      · intro d _ hne
        refine Finset.sum_eq_zero fun j0 _ => Finset.sum_eq_zero fun j2 _ => ?_
        have hnc : ¬(a + b + k = d ∧ j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2) := fun h => hne h.1.symm
        simp only [termH]; simp only [hnc, ↓reduceIte]; ring
      · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun j0 hj0 =>
      Finset.sum_congr rfl fun j2 hj2 => by
        rw [hsumH_eq flatMonoms d j0 j2 (Finset.mem_range.mp hd) (by have := Finset.mem_range.mp hj2; omega)]]
  exact hlist flatMonoms flatMonoms_deg17


def sumM1 (H : List (List (List SNat))) (m j0 j2 : Nat) : SNat :=
  let rec go (d : Nat) (acc : SNat) : List (List (List SNat)) → SNat
    | [] => acc
    | Hd :: rest =>
      let d2 := Nat.mul 2 d
      if Nat.ble (Nat.add j0 j2) d2 && Nat.ble d2 (Nat.add (Nat.add m j0) j2) then
        let j1 := Nat.sub (Nat.sub d2 j0) j2
        let q := Nat.sub m j1
        let w := Nat.mul (pow6Tbl35.getD j1 0) (choose34 (Nat.sub 34 d2) q)
        go (Nat.add d 1) (snatAdd acc (snatScaleN w (getTri Hd j0 j2))) rest
      else go (Nat.add d 1) acc rest
  go 0 (.p 0) H

def checkM1Slice (H : List (List (List SNat))) (m : Nat) (M1m : List (List SNat)) : Bool :=
  let rem := Nat.sub 34 m
  (List.range (Nat.add rem 1)).all fun j0 =>
    (List.range (Nat.add (Nat.sub rem j0) 1)).all fun j2 =>
      snatEqC2 (sumM1 H m j0 j2) (getTri M1m j0 j2)

private lemma sumM1_go_toReal (m j0 j2 : Nat) (hmj : m + j0 + j2 ≤ 34) :
    ∀ (d0 : Nat) (ls : List (List (List SNat))) (acc : SNat), d0 + ls.length ≤ 18 →
      (sumM1.go m j0 j2 d0 acc ls).toReal = acc.toReal +
        ∑ k ∈ Finset.range ls.length,
          (if j0 + j2 ≤ 2 * (d0 + k) ∧ 2 * (d0 + k) ≤ m + j0 + j2 then
            (getTri (ls.getD k []) j0 j2).toReal * (6 : ℝ) ^ (2 * (d0 + k) - j0 - j2) *
              ((Nat.choose (34 - 2 * (d0 + k)) (m - (2 * (d0 + k) - j0 - j2)) : Nat) : ℝ)
          else 0)
  | _, [], acc, _ => by simp [sumM1.go]
  | d0, Hd :: rest, acc, hlen => by
    simp only [sumM1.go, List.length_cons, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
    rw [Finset.sum_range_succ']
    have hrest : (d0 + 1) + rest.length ≤ 18 := by simp only [List.length_cons] at hlen; omega
    have hshift : ∀ k ∈ Finset.range rest.length,
        (if j0 + j2 ≤ 2 * (d0 + (k + 1)) ∧ 2 * (d0 + (k + 1)) ≤ m + j0 + j2 then
          (getTri ((Hd :: rest).getD (k + 1) []) j0 j2).toReal * (6 : ℝ) ^ (2 * (d0 + (k + 1)) - j0 - j2) *
            ((Nat.choose (34 - 2 * (d0 + (k + 1))) (m - (2 * (d0 + (k + 1)) - j0 - j2)) : Nat) : ℝ)
        else 0) =
        (if j0 + j2 ≤ 2 * (d0 + 1 + k) ∧ 2 * (d0 + 1 + k) ≤ m + j0 + j2 then
          (getTri (rest.getD k []) j0 j2).toReal * (6 : ℝ) ^ (2 * (d0 + 1 + k) - j0 - j2) *
            ((Nat.choose (34 - 2 * (d0 + 1 + k)) (m - (2 * (d0 + 1 + k) - j0 - j2)) : Nat) : ℝ)
        else 0) := by
      intro k _; simp only [List.getD_cons_succ, show d0 + (k + 1) = d0 + 1 + k by omega]
    rw [Finset.sum_congr rfl hshift]
    by_cases hcond : j0 + j2 ≤ 2 * d0 ∧ 2 * d0 ≤ m + j0 + j2
    · have hb1 : Nat.ble (j0 + j2) (2 * d0) = true := Nat.ble_eq.mpr hcond.1
      have hb2 : Nat.ble (2 * d0) (m + j0 + j2) = true := Nat.ble_eq.mpr hcond.2
      simp only [hb1, hb2, Bool.and_self, ↓reduceIte]
      rw [sumM1_go_toReal m j0 j2 hmj (d0 + 1) rest _ hrest, snatAdd_toReal, snatScaleN_toReal]
      have hd0 : d0 ≤ 17 := by simp only [List.length_cons] at hlen; omega
      rw [pow6Tbl35_getD _ (by omega), choose34_eq_choose _ _ (by omega)]
      simp only [Nat.add_zero, hcond.1, hcond.2, and_self, ↓reduceIte, List.getD_cons_zero,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    · have hbf : (Nat.ble (j0 + j2) (2 * d0) && Nat.ble (2 * d0) (m + j0 + j2)) = false := by
        cases h1 : Nat.ble (j0 + j2) (2 * d0) <;> cases h2 : Nat.ble (2 * d0) (m + j0 + j2) <;> simp
        exact hcond ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [sumM1_go_toReal m j0 j2 hmj (d0 + 1) rest acc hrest]
      simp only [hcond, ↓reduceIte, add_zero]

theorem stage2_M1_sound (H : List (List (List SNat))) (hHlen : H.length = 18)
    (M1 : Nat → List (List SNat)) (hM1 : ∀ m ∈ Finset.range 35, checkM1Slice H m (M1 m) = true)
    (A C W l2 : ℝ) :
    ∑ d ∈ Finset.range 18, (W + l2) ^ (34 - 2 * d) *
      ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
        (getTri (H.getD d []) j0 j2).toReal * A ^ j0 * (6 * l2) ^ (2 * d - j0 - j2) * C ^ j2 =
    ∑ m ∈ Finset.range 35, l2 ^ m *
      ∑ j0 ∈ Finset.range (35 - m), ∑ j2 ∈ Finset.range (35 - m - j0),
        (getTri (M1 m) j0 j2).toReal * A ^ j0 * C ^ j2 * W ^ (34 - m - j0 - j2) := by
  let F : Nat → Nat → Nat → Nat → ℝ := fun d j0 j2 m =>
    if j0 + j2 ≤ 2 * d ∧ 2 * d ≤ m + j0 + j2 ∧ m + j0 + j2 ≤ 34 then
      (getTri (H.getD d []) j0 j2).toReal * (6 : ℝ) ^ (2 * d - j0 - j2) *
        ((Nat.choose (34 - 2 * d) (m - (2 * d - j0 - j2)) : Nat) : ℝ) *
        l2 ^ m * A ^ j0 * C ^ j2 * W ^ (34 - m - j0 - j2)
    else 0
  have hLHS :
      (∑ d ∈ Finset.range 18, (W + l2) ^ (34 - 2 * d) *
        ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
          (getTri (H.getD d []) j0 j2).toReal * A ^ j0 * (6 * l2) ^ (2 * d - j0 - j2) * C ^ j2) =
      ∑ d ∈ Finset.range 18, ∑ j0 ∈ Finset.range 35, ∑ j2 ∈ Finset.range 35, ∑ m ∈ Finset.range 35, F d j0 j2 m := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd17 : d ≤ 17 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : 2 * d + 1 ≤ 35))]
    · refine Finset.sum_congr rfl fun j0 hj0 => ?_
      have hj0' : j0 ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj0)
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : 2 * d + 1 - j0 ≤ 35))]
      · refine Finset.sum_congr rfl fun j2 hj2 => ?_
        have hj2' : j0 + j2 ≤ 2 * d := by have := Finset.mem_range.mp hj2; omega
        rw [show W + l2 = l2 + W by ring, add_pow, Finset.sum_mul]
        set j1 := 2 * d - j0 - j2
        have hsh := sum_range_shift_ind j1 (34 - 2 * d) 35 (by omega) (fun m =>
          (getTri (H.getD d []) j0 j2).toReal * (6 : ℝ) ^ j1 *
            ((Nat.choose (34 - 2 * d) (m - j1) : Nat) : ℝ) *
            l2 ^ m * A ^ j0 * C ^ j2 * W ^ (34 - m - j0 - j2))
        have hterm : (∑ q ∈ Finset.range (34 - 2 * d + 1),
            l2 ^ q * W ^ (34 - 2 * d - q) * ↑(Nat.choose (34 - 2 * d) q) *
              ((getTri (H.getD d []) j0 j2).toReal * A ^ j0 * (6 * l2) ^ j1 * C ^ j2)) =
            ∑ q ∈ Finset.range (34 - 2 * d + 1),
              (getTri (H.getD d []) j0 j2).toReal * (6 : ℝ) ^ j1 *
                ((Nat.choose (34 - 2 * d) ((j1 + q) - j1) : Nat) : ℝ) *
                l2 ^ (j1 + q) * A ^ j0 * C ^ j2 * W ^ (34 - (j1 + q) - j0 - j2) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq' : q ≤ 34 - 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          rw [Nat.add_sub_cancel_left, mul_pow, pow_add, show 34 - (j1 + q) - j0 - j2 = 34 - 2 * d - q by omega]
          ring
        rw [hterm, hsh]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [F, j1]
        split_ifs <;> first | rfl | omega
      · intro j2 _ hnm
        refine Finset.sum_eq_zero fun m _ => ?_
        have hnc : ¬(j0 + j2 ≤ 2 * d ∧ 2 * d ≤ m + j0 + j2 ∧ m + j0 + j2 ≤ 34) := by
          intro h; exact hnm (Finset.mem_range.mpr (by omega))
        simp only [F]; simp only [hnc, ↓reduceIte]
    · intro j0 _ hnm
      refine Finset.sum_eq_zero fun j2 _ => Finset.sum_eq_zero fun m _ => ?_
      have hnc : ¬(j0 + j2 ≤ 2 * d ∧ 2 * d ≤ m + j0 + j2 ∧ m + j0 + j2 ≤ 34) := by
        intro h; exact hnm (Finset.mem_range.mpr (by omega))
      simp only [F]; simp only [hnc, ↓reduceIte]
  have hRHS :
      (∑ m ∈ Finset.range 35, l2 ^ m *
        ∑ j0 ∈ Finset.range (35 - m), ∑ j2 ∈ Finset.range (35 - m - j0),
          (getTri (M1 m) j0 j2).toReal * A ^ j0 * C ^ j2 * W ^ (34 - m - j0 - j2)) =
      ∑ m ∈ Finset.range 35, ∑ j0 ∈ Finset.range 35, ∑ j2 ∈ Finset.range 35, ∑ d ∈ Finset.range 18, F d j0 j2 m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ 34 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hchk := hM1 m hm
    simp only [checkM1Slice, List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at hchk
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : 35 - m ≤ 35))]
    · refine Finset.sum_congr rfl fun j0 hj0 => ?_
      have hj0' : j0 ≤ 34 - m := by have := Finset.mem_range.mp hj0; omega
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : 35 - m - j0 ≤ 35))]
      · refine Finset.sum_congr rfl fun j2 hj2 => ?_
        have hj2' : m + j0 + j2 ≤ 34 := by have := Finset.mem_range.mp hj2; omega
        have heq := (snatEqC2_sound _ _ (hchk j0 (by omega) j2 (by omega))).symm
        rw [heq]; unfold sumM1
        have hgo := sumM1_go_toReal m j0 j2 hj2' 0 H (.p 0) (by omega)
        rw [snat_p0_toReal, zero_add, hHlen] at hgo
        rw [hgo, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [F, Nat.zero_add]
        split_ifs <;> first | (exfalso; omega) | ring
      · intro j2 _ hnm
        refine Finset.sum_eq_zero fun d _ => ?_
        have hnc : ¬(j0 + j2 ≤ 2 * d ∧ 2 * d ≤ m + j0 + j2 ∧ m + j0 + j2 ≤ 34) := by
          intro h; exact hnm (Finset.mem_range.mpr (by omega))
        simp only [F]; simp only [hnc, ↓reduceIte]
    · intro j0 _ hnm
      refine Finset.sum_eq_zero fun j2 _ => Finset.sum_eq_zero fun d _ => ?_
      have hnc : ¬(j0 + j2 ≤ 2 * d ∧ 2 * d ≤ m + j0 + j2 ∧ m + j0 + j2 ≤ 34) := by
        intro h; exact hnm (Finset.mem_range.mpr (by omega))
      simp only [F]; simp only [hnc, ↓reduceIte]
  rw [hLHS, hRHS]
  trans (∑ d ∈ Finset.range 18, ∑ m ∈ Finset.range 35, ∑ j0 ∈ Finset.range 35, ∑ j2 ∈ Finset.range 35, F d j0 j2 m)
  · refine Finset.sum_congr rfl fun d _ => ?_
    trans (∑ j0 ∈ Finset.range 35, ∑ m ∈ Finset.range 35, ∑ j2 ∈ Finset.range 35, F d j0 j2 m)
    · refine Finset.sum_congr rfl fun j0 _ => Finset.sum_comm
    · exact Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    trans (∑ j0 ∈ Finset.range 35, ∑ d ∈ Finset.range 18, ∑ j2 ∈ Finset.range 35, F d j0 j2 m)
    · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun j0 _ => Finset.sum_comm


def sumM2 (rem : Nat) (M1s : List (List SNat)) (p s3 : Nat) : SNat :=
  let hi := Nat.min rem (Nat.add p s3)
  let cnt := Nat.add (Nat.sub hi p) 1
  snatLoop (fun j0 =>
    let j2 := Nat.sub (Nat.add p s3) j0
    let w := Nat.mul (choose34 j0 p) (pow3Tbl35.getD s3 0)
    snatScaleN w (getTri M1s j0 j2)) cnt p (.p 0)

def computeM2 (rem : Nat) (M1s : List (List SNat)) : List (List SNat) :=
  (List.range (Nat.add rem 1)).map fun p =>
    (List.range (Nat.add (Nat.sub rem p) 1)).map fun s3 =>
      sumM2 rem M1s p s3

def sumM3 (rem : Nat) (M2s : List (List SNat)) (p k3 : Nat) : SNat :=
  snatLoop (fun s3 =>
    let w := choose34 (Nat.sub (Nat.sub rem p) s3) (Nat.sub k3 s3)
    snatScaleN w (getTri M2s p s3)) (Nat.add k3 1) 0 (.p 0)

def computeM3 (rem : Nat) (M2s : List (List SNat)) : List (List SNat) :=
  (List.range (Nat.add rem 1)).map fun p =>
    (List.range (Nat.add (Nat.sub rem p) 1)).map fun k3 =>
      sumM3 rem M2s p k3

def sumM4a (N k3 : Nat) (M3s : List (List SNat)) (a : Nat) : SNat :=
  snatLoop (fun p =>
    let w := Nat.mul (choose34 p a) (Nat.mul (pow2Tbl35.getD a 0) (pow4Tbl35.getD (Nat.sub p a) 0))
    snatScaleN w (getTri M3s p k3)) (Nat.add (Nat.sub N a) 1) a (.p 0)

def computeM4a (rem k3 : Nat) (M3s : List (List SNat)) : List SNat :=
  let N := Nat.sub rem k3
  (List.range (Nat.add N 1)).map fun a => sumM4a N k3 M3s a

def sumGRow (N : Nat) (M4row : List SNat) (i1 : Nat) : SNat :=
  snatLoop (fun a =>
    let w := choose34 (Nat.sub N a) i1
    snatScaleN w (M4row.getD a (.p 0))) (Nat.add (Nat.sub N i1) 1) 0 (.p 0)

def computeGFromM1 (rem : Nat) (M1s : List (List SNat)) : List (List SNat) :=
  let M2s := computeM2 rem M1s
  let M3s := computeM3 rem M2s
  (List.range (Nat.add rem 1)).map fun k3 =>
    let N := Nat.sub rem k3
    let M4row := computeM4a rem k3 M3s
    (List.range (Nat.add N 1)).map fun i1 =>
      sumGRow N M4row i1

def checkGSliceWithSplit (m : Nat) (Gslice : List (List SNat)) (Gk0row Gk1row : List SNat) : Bool :=
  let rem := Nat.sub 34 m
  (List.range (Nat.add rem 1)).all fun k3 =>
    let N := Nat.sub rem k3
    if Nat.beq k3 0 then
      (List.range (Nat.add N 1)).all fun i1 =>
        snatEqC2 (getTri Gslice 0 i1) (Gk0row.getD i1 (.p 0))
    else if Nat.beq k3 1 then
      (List.range (Nat.add N 1)).all fun i1 =>
        snatEqC2 (getTri Gslice 1 i1) (Gk1row.getD i1 (.p 0))
    else
      (List.range (Nat.add N 1)).all fun i1 =>
        isNegSNat (getTri Gslice k3 i1)

lemma getTri_computeM2 (rem : Nat) (M1s : List (List SNat)) (p s3 : Nat) (hp : p ≤ rem) (hs3 : p + s3 ≤ rem) :
    getTri (computeM2 rem M1s) p s3 = sumM2 rem M1s p s3 := by
  simp only [getTri, computeM2, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simp [Nat.add_eq]; omega : p < Nat.add rem 1), Option.map_some, Option.getD_some,
    List.getElem?_range (by simp [Nat.add_eq, Nat.sub_eq]; omega : s3 < Nat.add (Nat.sub rem p) 1)]

lemma getTri_computeM3 (rem : Nat) (M2s : List (List SNat)) (p k3 : Nat) (hp : p ≤ rem) (hk3 : p + k3 ≤ rem) :
    getTri (computeM3 rem M2s) p k3 = sumM3 rem M2s p k3 := by
  simp only [getTri, computeM3, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simp [Nat.add_eq]; omega : p < Nat.add rem 1), Option.map_some, Option.getD_some,
    List.getElem?_range (by simp [Nat.add_eq, Nat.sub_eq]; omega : k3 < Nat.add (Nat.sub rem p) 1)]

lemma getD_computeM4a (rem k3 a : Nat) (M3s : List (List SNat)) (ha : a ≤ rem - k3) :
    (computeM4a rem k3 M3s).getD a (.p 0) = sumM4a (rem - k3) k3 M3s a := by
  simp only [computeM4a, List.getD_eq_getElem?_getD, List.getElem?_map, Nat.sub_eq, Nat.add_eq]
  rw [List.getElem?_range (by omega : a < rem - k3 + 1)]
  rfl

lemma getTri_computeGFromM1 (rem : Nat) (M1s : List (List SNat)) (k3 i1 : Nat) (hk3 : k3 ≤ rem) (hi1 : i1 ≤ rem - k3) :
    getTri (computeGFromM1 rem M1s) k3 i1 =
      sumGRow (rem - k3) (computeM4a rem k3 (computeM3 rem (computeM2 rem M1s))) i1 := by
  simp only [getTri, computeGFromM1, List.getD_eq_getElem?_getD, Nat.sub_eq, Nat.add_eq]
  rw [List.getElem?_map, List.getElem?_range (by omega : k3 < rem + 1)]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getElem?_map, List.getElem?_range (by omega : i1 < rem - k3 + 1)]
  rfl

theorem stage3_computeM2_sound (rem : Nat) (hrem : rem ≤ 34) (M1s : List (List SNat)) (X l3 W : ℝ) :
    ∑ j0 ∈ Finset.range (rem + 1), ∑ j2 ∈ Finset.range (rem + 1 - j0),
      (getTri M1s j0 j2).toReal * (X + 3 * l3) ^ j0 * (3 * l3) ^ j2 * W ^ (rem - j0 - j2) =
    ∑ p ∈ Finset.range (rem + 1), ∑ s3 ∈ Finset.range (rem + 1 - p),
      (getTri (computeM2 rem M1s) p s3).toReal * X ^ p * l3 ^ s3 * W ^ (rem - p - s3) := by
  let F : Nat → Nat → Nat → ℝ := fun j0 p s3 =>
    if p ≤ j0 ∧ j0 ≤ p + s3 ∧ p + s3 ≤ rem then
      (getTri M1s j0 (p + s3 - j0)).toReal * ((Nat.choose j0 p : Nat) : ℝ) * (3 : ℝ) ^ s3 *
        X ^ p * l3 ^ s3 * W ^ (rem - p - s3)
    else 0
  have hLHS :
      (∑ j0 ∈ Finset.range (rem + 1), ∑ j2 ∈ Finset.range (rem + 1 - j0),
        (getTri M1s j0 j2).toReal * (X + 3 * l3) ^ j0 * (3 * l3) ^ j2 * W ^ (rem - j0 - j2)) =
      ∑ j0 ∈ Finset.range (rem + 1), ∑ p ∈ Finset.range (rem + 1), ∑ s3 ∈ Finset.range (rem + 1), F j0 p s3 := by
    refine Finset.sum_congr rfl fun j0 hj0 => ?_
    have hj0' : j0 ≤ rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj0)
    have hexp : ∀ j2 ∈ Finset.range (rem + 1 - j0),
        (getTri M1s j0 j2).toReal * (X + 3 * l3) ^ j0 * (3 * l3) ^ j2 * W ^ (rem - j0 - j2) =
        ∑ p ∈ Finset.range (j0 + 1),
          (getTri M1s j0 j2).toReal * ((Nat.choose j0 p : Nat) : ℝ) * (3 : ℝ) ^ (j0 - p + j2) *
            X ^ p * l3 ^ (j0 - p + j2) * W ^ (rem - j0 - j2) := by
      intro j2 _
      rw [add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : j0 + 1 ≤ rem + 1))]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ≤ j0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hsh := sum_range_shift_ind (j0 - p) (rem - j0) (rem + 1) (by omega) (fun s3 =>
        (getTri M1s j0 (p + s3 - j0)).toReal * ((Nat.choose j0 p : Nat) : ℝ) * (3 : ℝ) ^ s3 *
          X ^ p * l3 ^ s3 * W ^ (rem - p - s3))
      have hterm : (∑ j2 ∈ Finset.range (rem + 1 - j0),
          (getTri M1s j0 j2).toReal * ((Nat.choose j0 p : Nat) : ℝ) * (3 : ℝ) ^ (j0 - p + j2) *
            X ^ p * l3 ^ (j0 - p + j2) * W ^ (rem - j0 - j2)) =
          ∑ j2 ∈ Finset.range (rem - j0 + 1),
            (getTri M1s j0 (p + (j0 - p + j2) - j0)).toReal * ((Nat.choose j0 p : Nat) : ℝ) *
              (3 : ℝ) ^ (j0 - p + j2) * X ^ p * l3 ^ (j0 - p + j2) * W ^ (rem - p - (j0 - p + j2)) := by
        rw [show rem + 1 - j0 = rem - j0 + 1 by omega]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        rw [show p + (j0 - p + j2) - j0 = j2 by omega, show rem - p - (j0 - p + j2) = rem - j0 - j2 by omega]
      rw [hterm, hsh]
      refine Finset.sum_congr rfl fun s3 _ => ?_
      simp only [F]
      split_ifs <;> first | rfl | omega
    · intro p _ hnm
      refine Finset.sum_eq_zero fun s3 _ => ?_
      simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
  have hRHS :
      (∑ p ∈ Finset.range (rem + 1), ∑ s3 ∈ Finset.range (rem + 1 - p),
        (getTri (computeM2 rem M1s) p s3).toReal * X ^ p * l3 ^ s3 * W ^ (rem - p - s3)) =
      ∑ p ∈ Finset.range (rem + 1), ∑ s3 ∈ Finset.range (rem + 1), ∑ j0 ∈ Finset.range (rem + 1), F j0 p s3 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p ≤ rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [← Finset.sum_subset (Finset.range_mono (by omega : rem + 1 - p ≤ rem + 1))]
    · refine Finset.sum_congr rfl fun s3 hs3 => ?_
      have hs3' : p + s3 ≤ rem := by have := Finset.mem_range.mp hs3; omega
      rw [getTri_computeM2 rem M1s p s3 hp' hs3']
      unfold sumM2
      rw [snatLoop_toReal, snat_p0_toReal, zero_add, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      have hcnt : Nat.add (Nat.sub (Nat.min rem (Nat.add p s3)) p) 1 = s3 + 1 := by
        simp only [Nat.add_eq, Nat.sub_eq, Nat.min_def]; split_ifs <;> omega
      rw [hcnt]
      have hsh := sum_range_shift_ind p s3 (rem + 1) (by omega) (fun j0 =>
        (getTri M1s j0 (p + s3 - j0)).toReal * ((Nat.choose j0 p : Nat) : ℝ) * (3 : ℝ) ^ s3 *
          X ^ p * l3 ^ s3 * W ^ (rem - p - s3))
      have hterm : (∑ i ∈ Finset.range (s3 + 1),
          (snatScaleN (Nat.mul (choose34 (p + i) p) (pow3Tbl35.getD s3 0))
            (getTri M1s (p + i) (Nat.sub (Nat.add p s3) (p + i)))).toReal * X ^ p * l3 ^ s3 * W ^ (rem - p - s3)) =
          ∑ i ∈ Finset.range (s3 + 1),
            (getTri M1s (p + i) (p + s3 - (p + i))).toReal * ((Nat.choose (p + i) p : Nat) : ℝ) * (3 : ℝ) ^ s3 *
              X ^ p * l3 ^ s3 * W ^ (rem - p - s3) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ s3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [snatScaleN_toReal, Nat.mul_eq, Nat.sub_eq, Nat.add_eq,
            choose34_eq_choose (p + i) p (by omega), pow3Tbl35_getD s3 (by omega)]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [hterm, hsh]
      refine Finset.sum_congr rfl fun j0 _ => ?_
      simp only [F]
      split_ifs <;> first | rfl | omega
    · intro s3 _ hnm
      refine Finset.sum_eq_zero fun j0 _ => ?_
      simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
  rw [hLHS, hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_comm

theorem stage4_computeM3_sound (rem : Nat) (hrem : rem ≤ 34) (M2s : List (List SNat)) (X U l3 : ℝ) :
    ∑ p ∈ Finset.range (rem + 1), ∑ s3 ∈ Finset.range (rem + 1 - p),
      (getTri M2s p s3).toReal * X ^ p * l3 ^ s3 * (U + l3) ^ (rem - p - s3) =
    ∑ k3 ∈ Finset.range (rem + 1), l3 ^ k3 *
      ∑ p ∈ Finset.range (rem + 1 - k3),
        (getTri (computeM3 rem M2s) p k3).toReal * X ^ p * U ^ (rem - k3 - p) := by
  have hinner : ∀ p ∈ Finset.range (rem + 1),
      (∑ s3 ∈ Finset.range (rem + 1 - p), (getTri M2s p s3).toReal * X ^ p * l3 ^ s3 * (U + l3) ^ (rem - p - s3)) =
      ∑ k3 ∈ Finset.range (rem + 1 - p), (getTri (computeM3 rem M2s) p k3).toReal * X ^ p * l3 ^ k3 * U ^ (rem - p - k3) := by
    intro p hp
    have hp' : p ≤ rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    let F : Nat → Nat → ℝ := fun s3 k3 =>
      if s3 ≤ k3 then
        (getTri M2s p s3).toReal * ((Nat.choose (rem - p - s3) (k3 - s3) : Nat) : ℝ) *
          X ^ p * l3 ^ k3 * U ^ (rem - p - k3)
      else 0
    have hL : (∑ s3 ∈ Finset.range (rem + 1 - p), (getTri M2s p s3).toReal * X ^ p * l3 ^ s3 * (U + l3) ^ (rem - p - s3)) =
        ∑ s3 ∈ Finset.range (rem + 1 - p), ∑ k3 ∈ Finset.range (rem + 1 - p), F s3 k3 := by
      refine Finset.sum_congr rfl fun s3 hs3 => ?_
      have hs3' : s3 ≤ rem - p := by have := Finset.mem_range.mp hs3; omega
      rw [show U + l3 = l3 + U by ring, add_pow, Finset.mul_sum]
      have hsh := sum_range_shift_ind s3 (rem - p - s3) (rem + 1 - p) (by omega) (fun k3 =>
        (getTri M2s p s3).toReal * ((Nat.choose (rem - p - s3) (k3 - s3) : Nat) : ℝ) *
          X ^ p * l3 ^ k3 * U ^ (rem - p - k3))
      have hterm : (∑ q ∈ Finset.range (rem - p - s3 + 1),
          (getTri M2s p s3).toReal * X ^ p * l3 ^ s3 * (l3 ^ q * U ^ (rem - p - s3 - q) * ↑(Nat.choose (rem - p - s3) q))) =
          ∑ q ∈ Finset.range (rem - p - s3 + 1),
            (getTri M2s p s3).toReal * ((Nat.choose (rem - p - s3) ((s3 + q) - s3) : Nat) : ℝ) *
              X ^ p * l3 ^ (s3 + q) * U ^ (rem - p - (s3 + q)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Nat.add_sub_cancel_left, pow_add, show rem - p - (s3 + q) = rem - p - s3 - q by omega]; ring
      rw [hterm, hsh]
      refine Finset.sum_congr rfl fun k3 hk3 => ?_
      have hk3' : k3 ≤ rem - p := by have := Finset.mem_range.mp hk3; omega
      simp only [F]
      split_ifs <;> first | rfl | omega
    have hR : (∑ k3 ∈ Finset.range (rem + 1 - p), (getTri (computeM3 rem M2s) p k3).toReal * X ^ p * l3 ^ k3 * U ^ (rem - p - k3)) =
        ∑ k3 ∈ Finset.range (rem + 1 - p), ∑ s3 ∈ Finset.range (rem + 1 - p), F s3 k3 := by
      refine Finset.sum_congr rfl fun k3 hk3 => ?_
      have hk3' : p + k3 ≤ rem := by have := Finset.mem_range.mp hk3; omega
      rw [getTri_computeM3 rem M2s p k3 hp' hk3']
      unfold sumM3
      rw [snatLoop_toReal, snat_p0_toReal, zero_add, Nat.add_eq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k3 + 1 ≤ rem + 1 - p))]
      · refine Finset.sum_congr rfl fun s3 hs3 => ?_
        have hs3' : s3 ≤ k3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs3)
        rw [Nat.zero_add, snatScaleN_toReal, Nat.sub_eq, Nat.sub_eq, Nat.sub_eq,
            choose34_eq_choose _ _ (by omega)]
        simp only [F]; simp only [hs3', ↓reduceIte]; ring
      · intro s3 _ hnm
        simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
    rw [hL, hR, Finset.sum_comm]
  rw [Finset.sum_congr rfl hinner]
  rw [sum_tri_comm rem (fun p k3 => (getTri (computeM3 rem M2s) p k3).toReal * X ^ p * l3 ^ k3 * U ^ (rem - p - k3))]
  refine Finset.sum_congr rfl fun k3 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show rem - p - k3 = rem - k3 - p by omega]; ring

theorem stage5_computeG_eq (rem : Nat) (hrem : rem ≤ 34) (M1s : List (List SNat)) (l0 l1 l3 : ℝ) :
    ∑ k3 ∈ Finset.range (rem + 1), l3 ^ k3 *
      ∑ p ∈ Finset.range (rem + 1 - k3),
        (getTri (computeM3 rem (computeM2 rem M1s)) p k3).toReal * (6 * l0 + 4 * l1) ^ p * (l0 + l1) ^ (rem - k3 - p) =
    ∑ k3 ∈ Finset.range (rem + 1), l3 ^ k3 *
      ∑ i1 ∈ Finset.range (rem + 1 - k3),
        (getTri (computeGFromM1 rem M1s) k3 i1).toReal * l1 ^ i1 * l0 ^ (rem - k3 - i1) := by
  set M3s := computeM3 rem (computeM2 rem M1s)
  refine Finset.sum_congr rfl fun k3 hk3 => ?_
  have hk3' : k3 ≤ rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk3)
  set N := rem - k3
  have hN : N ≤ 34 := by omega
  rw [show rem + 1 - k3 = N + 1 by omega]
  congr 1
  set M4row := computeM4a rem k3 M3s
  have hstep5a :
      (∑ p ∈ Finset.range (N + 1), (getTri M3s p k3).toReal * (6 * l0 + 4 * l1) ^ p * (l0 + l1) ^ (N - p)) =
      ∑ a ∈ Finset.range (N + 1), (M4row.getD a (.p 0)).toReal * l0 ^ a * (l0 + l1) ^ (N - a) := by
    let F : Nat → Nat → ℝ := fun p a =>
      if a ≤ p then
        (getTri M3s p k3).toReal * ((Nat.choose p a : Nat) : ℝ) * (2 : ℝ) ^ a * (4 : ℝ) ^ (p - a) *
          l0 ^ a * (l0 + l1) ^ (N - a)
      else 0
    have hL : (∑ p ∈ Finset.range (N + 1), (getTri M3s p k3).toReal * (6 * l0 + 4 * l1) ^ p * (l0 + l1) ^ (N - p)) =
        ∑ p ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1), F p a := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [show 6 * l0 + 4 * l1 = 2 * l0 + 4 * (l0 + l1) by ring, add_pow, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : p + 1 ≤ N + 1))]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        simp only [F]; simp only [ha', ↓reduceIte]
        rw [mul_pow, mul_pow, show (l0 + l1) ^ (N - a) = (l0 + l1) ^ (p - a) * (l0 + l1) ^ (N - p) by
          rw [← pow_add]; congr 1; omega]
        ring
      · intro a _ hnm
        simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
    have hR : (∑ a ∈ Finset.range (N + 1), (M4row.getD a (.p 0)).toReal * l0 ^ a * (l0 + l1) ^ (N - a)) =
        ∑ a ∈ Finset.range (N + 1), ∑ p ∈ Finset.range (N + 1), F p a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have heq := getD_computeM4a rem k3 a M3s ha'
      rw [heq]; unfold sumM4a
      rw [snatLoop_toReal, snat_p0_toReal, zero_add, Nat.add_eq, Nat.sub_eq, Finset.sum_mul, Finset.sum_mul]
      have hsh := sum_range_shift_ind a (N - a) (N + 1) (by omega) (fun p =>
        (getTri M3s p k3).toReal * ((Nat.choose p a : Nat) : ℝ) * (2 : ℝ) ^ a * (4 : ℝ) ^ (p - a) *
          l0 ^ a * (l0 + l1) ^ (N - a))
      have hterm : (∑ i ∈ Finset.range (N - a + 1),
          (snatScaleN (Nat.mul (choose34 (a + i) a) (Nat.mul (pow2Tbl35.getD a 0) (pow4Tbl35.getD (Nat.sub (a + i) a) 0)))
            (getTri M3s (a + i) k3)).toReal * l0 ^ a * (l0 + l1) ^ (N - a)) =
          ∑ i ∈ Finset.range (N - a + 1),
            (getTri M3s (a + i) k3).toReal * ((Nat.choose (a + i) a : Nat) : ℝ) * (2 : ℝ) ^ a * (4 : ℝ) ^ (a + i - a) *
              l0 ^ a * (l0 + l1) ^ (N - a) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ N - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [snatScaleN_toReal, Nat.mul_eq, Nat.mul_eq, Nat.sub_eq,
            choose34_eq_choose (a + i) a (by omega), pow2Tbl35_getD a (by omega), pow4Tbl35_getD (a + i - a) (by omega)]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [hterm, hsh]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      simp only [F]
      split_ifs <;> first | rfl | omega
    rw [hL, hR, Finset.sum_comm]
  have hstep5b :
      (∑ a ∈ Finset.range (N + 1), (M4row.getD a (.p 0)).toReal * l0 ^ a * (l0 + l1) ^ (N - a)) =
      ∑ i1 ∈ Finset.range (N + 1), (getTri (computeGFromM1 rem M1s) k3 i1).toReal * l1 ^ i1 * l0 ^ (N - i1) := by
    let F : Nat → Nat → ℝ := fun a i1 =>
      if a + i1 ≤ N then
        (M4row.getD a (.p 0)).toReal * ((Nat.choose (N - a) i1 : Nat) : ℝ) * l1 ^ i1 * l0 ^ (N - i1)
      else 0
    have hL : (∑ a ∈ Finset.range (N + 1), (M4row.getD a (.p 0)).toReal * l0 ^ a * (l0 + l1) ^ (N - a)) =
        ∑ a ∈ Finset.range (N + 1), ∑ i1 ∈ Finset.range (N + 1), F a i1 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [show l0 + l1 = l1 + l0 by ring, add_pow, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : N - a + 1 ≤ N + 1))]
      · refine Finset.sum_congr rfl fun i1 hi1 => ?_
        have hi1' : a + i1 ≤ N := by have := Finset.mem_range.mp hi1; omega
        simp only [F]; simp only [hi1', ↓reduceIte]
        rw [show l0 ^ (N - i1) = l0 ^ a * l0 ^ (N - a - i1) by rw [← pow_add]; congr 1; omega]
        ring
      · intro i1 _ hnm
        simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
    have hR : (∑ i1 ∈ Finset.range (N + 1), (getTri (computeGFromM1 rem M1s) k3 i1).toReal * l1 ^ i1 * l0 ^ (N - i1)) =
        ∑ i1 ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1), F a i1 := by
      refine Finset.sum_congr rfl fun i1 hi1 => ?_
      have hi1' : i1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
      rw [getTri_computeGFromM1 rem M1s k3 i1 hk3' hi1']
      unfold sumGRow
      rw [snatLoop_toReal, snat_p0_toReal, zero_add, Nat.add_eq, Nat.sub_eq, Finset.sum_mul, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : N - i1 + 1 ≤ N + 1))]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a + i1 ≤ N := by have := Finset.mem_range.mp ha; omega
        rw [Nat.zero_add, snatScaleN_toReal, Nat.sub_eq, choose34_eq_choose (N - a) i1 (by omega)]
        simp only [F]; simp only [ha', ↓reduceIte]; ring
      · intro a _ hnm
        simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
    rw [hL, hR, Finset.sum_comm]
  exact hstep5a.trans hstep5b


def sumSub0 (R p2 : Nat) (Gk : List (List SNat)) : SNat :=
  snatLoop (fun m =>
    snatScaleN (choose34 m p2) (getTri Gk m (Nat.sub R m))) (Nat.add (Nat.sub R p2) 1) p2 (.p 0)

def sumSub1 (R p1 : Nat) (Gk : List (List SNat)) : SNat :=
  snatLoop (fun i1 =>
    snatScaleN (choose34 i1 p1) (getTri Gk (Nat.sub R i1) i1)) (Nat.add (Nat.sub R p1) 1) p1 (.p 0)

def checkSubTetNeg (N : Nat) (Gk : List (List SNat)) : Bool :=
  (List.range (Nat.add N 1)).all fun R =>
    (List.range (Nat.add R 1)).all fun p =>
      isNegSNat (sumSub0 R p Gk) && isNegSNat (sumSub1 R p Gk)

private lemma subtet0_neg_slice (N : Nat) (hN : N ≤ 34) (Gk : List (List SNat))
    (hchk : checkSubTetNeg N Gk = true)
    {l0 l1 l2 : ℝ} (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (_hl2 : 0 ≤ l2) (h12 : l1 ≤ l2) :
    (∑ m ∈ Finset.range (N + 1), l2 ^ m *
      ∑ i1 ∈ Finset.range (N + 1 - m), (getTri Gk m i1).toReal * l1 ^ i1 * l0 ^ (N - m - i1)) ≤
    -(∑ R ∈ Finset.range (N + 1), l0 ^ (N - R) * ((1 / 2 : ℝ) ^ R *
      ∑ p2 ∈ Finset.range (R + 1), (l2 - l1) ^ p2 * (2 * l1) ^ (R - p2))) := by
  simp only [checkSubTetNeg, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.add_eq] at hchk
  have hgroup :
      (∑ m ∈ Finset.range (N + 1), l2 ^ m *
        ∑ i1 ∈ Finset.range (N + 1 - m), (getTri Gk m i1).toReal * l1 ^ i1 * l0 ^ (N - m - i1)) =
      ∑ R ∈ Finset.range (N + 1), l0 ^ (N - R) *
        ∑ m ∈ Finset.range (R + 1), (getTri Gk m (R - m)).toReal * l2 ^ m * l1 ^ (R - m) := by
    let F : Nat → Nat → ℝ := fun m R =>
      if m ≤ R then (getTri Gk m (R - m)).toReal * l2 ^ m * l1 ^ (R - m) * l0 ^ (N - R) else 0
    have hL : (∑ m ∈ Finset.range (N + 1), l2 ^ m *
        ∑ i1 ∈ Finset.range (N + 1 - m), (getTri Gk m i1).toReal * l1 ^ i1 * l0 ^ (N - m - i1)) =
        ∑ m ∈ Finset.range (N + 1), ∑ R ∈ Finset.range (N + 1), F m R := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Finset.mul_sum]
      have hsh := sum_range_shift_ind m (N - m) (N + 1) (by omega) (fun R =>
        (getTri Gk m (R - m)).toReal * l2 ^ m * l1 ^ (R - m) * l0 ^ (N - R))
      have ht : (∑ i1 ∈ Finset.range (N + 1 - m), l2 ^ m * ((getTri Gk m i1).toReal * l1 ^ i1 * l0 ^ (N - m - i1))) =
          ∑ i1 ∈ Finset.range (N - m + 1),
            (getTri Gk m (m + i1 - m)).toReal * l2 ^ m * l1 ^ (m + i1 - m) * l0 ^ (N - (m + i1)) := by
        rw [show N + 1 - m = N - m + 1 by omega]
        refine Finset.sum_congr rfl fun i1 _ => ?_
        rw [Nat.add_sub_cancel_left, show N - (m + i1) = N - m - i1 by omega]; ring
      rw [ht, hsh]
      refine Finset.sum_congr rfl fun R hR => ?_
      have hR' : R ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
      simp only [F]; split_ifs <;> first | rfl | omega
    have hR : (∑ R ∈ Finset.range (N + 1), l0 ^ (N - R) *
        ∑ m ∈ Finset.range (R + 1), (getTri Gk m (R - m)).toReal * l2 ^ m * l1 ^ (R - m)) =
        ∑ R ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), F m R := by
      refine Finset.sum_congr rfl fun R hR => ?_
      have hR' : R ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : R + 1 ≤ N + 1))]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [F, hm', ↓reduceIte]; ring
      · intro m _ hnm
        have : ¬(m ≤ R) := by intro h; exact hnm (Finset.mem_range.mpr (by omega))
        simp only [F, this, ↓reduceIte]
    rw [hL, hR, Finset.sum_comm]
  rw [hgroup, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun R hR => ?_
  have hR' : R ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
  set m1 : ℝ := 2 * l1
  set m2 : ℝ := l2 - l1
  have hm1 : 0 ≤ m1 := by simp only [m1]; linarith
  have hm2 : 0 ≤ m2 := by simp only [m2]; linarith
  have hexp :
      (∑ m ∈ Finset.range (R + 1), (getTri Gk m (R - m)).toReal * l2 ^ m * l1 ^ (R - m)) =
      (1 / 2 : ℝ) ^ R * ∑ p2 ∈ Finset.range (R + 1),
        (sumSub0 R p2 Gk).toReal * (2 : ℝ) ^ p2 * m2 ^ p2 * m1 ^ (R - p2) := by
    have hmul2 : (2 : ℝ) ^ R * (∑ m ∈ Finset.range (R + 1), (getTri Gk m (R - m)).toReal * l2 ^ m * l1 ^ (R - m)) =
        ∑ p2 ∈ Finset.range (R + 1), (sumSub0 R p2 Gk).toReal * (2 : ℝ) ^ p2 * m2 ^ p2 * m1 ^ (R - p2) := by
      let G : Nat → Nat → ℝ := fun m p2 =>
        if p2 ≤ m then (getTri Gk m (R - m)).toReal * ((Nat.choose m p2 : Nat) : ℝ) *
          (2 : ℝ) ^ p2 * m2 ^ p2 * m1 ^ (R - p2) else 0
      have hL : (2 : ℝ) ^ R * (∑ m ∈ Finset.range (R + 1), (getTri Gk m (R - m)).toReal * l2 ^ m * l1 ^ (R - m)) =
          ∑ m ∈ Finset.range (R + 1), ∑ p2 ∈ Finset.range (R + 1), G m p2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have h2l : (2 : ℝ) ^ R * (l2 ^ m * l1 ^ (R - m)) = (2 * m2 + m1) ^ m * m1 ^ (R - m) := by
          have hl2eq : 2 * l2 = 2 * m2 + m1 := by simp only [m1, m2]; ring
          have hl1eq : 2 * l1 = m1 := by simp only [m1]
          rw [show (2 : ℝ) ^ R = (2 : ℝ) ^ m * (2 : ℝ) ^ (R - m) by rw [← pow_add]; congr 1; omega]
          rw [← hl2eq, ← hl1eq, mul_pow, mul_pow]; ring
        rw [show (2 : ℝ) ^ R * ((getTri Gk m (R - m)).toReal * l2 ^ m * l1 ^ (R - m)) =
            (getTri Gk m (R - m)).toReal * ((2 : ℝ) ^ R * (l2 ^ m * l1 ^ (R - m))) by ring,
            h2l, add_pow, Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ R + 1))]
        · refine Finset.sum_congr rfl fun p2 hp2 => ?_
          have hp2' : p2 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
          simp only [G, hp2', ↓reduceIte]
          rw [mul_pow, show m1 ^ (R - p2) = m1 ^ (m - p2) * m1 ^ (R - m) by rw [← pow_add]; congr 1; omega]
          ring
        · intro p2 _ hnm
          have : ¬(p2 ≤ m) := by intro h; exact hnm (Finset.mem_range.mpr (by omega))
          simp only [G, this, ↓reduceIte]
      have hR : (∑ p2 ∈ Finset.range (R + 1), (sumSub0 R p2 Gk).toReal * (2 : ℝ) ^ p2 * m2 ^ p2 * m1 ^ (R - p2)) =
          ∑ p2 ∈ Finset.range (R + 1), ∑ m ∈ Finset.range (R + 1), G m p2 := by
        refine Finset.sum_congr rfl fun p2 hp2 => ?_
        have hp2' : p2 ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
        unfold sumSub0
        rw [snatLoop_toReal, snat_p0_toReal, zero_add, Nat.add_eq, Nat.sub_eq,
            Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        have hsh := sum_range_shift_ind p2 (R - p2) (R + 1) (by omega) (fun m =>
          (getTri Gk m (R - m)).toReal * ((Nat.choose m p2 : Nat) : ℝ) *
            (2 : ℝ) ^ p2 * m2 ^ p2 * m1 ^ (R - p2))
        have ht : (∑ i ∈ Finset.range (R - p2 + 1),
            (snatScaleN (choose34 (p2 + i) p2) (getTri Gk (p2 + i) (Nat.sub R (p2 + i)))).toReal *
              (2 : ℝ) ^ p2 * m2 ^ p2 * m1 ^ (R - p2)) =
            ∑ i ∈ Finset.range (R - p2 + 1),
              (getTri Gk (p2 + i) (R - (p2 + i))).toReal * ((Nat.choose (p2 + i) p2 : Nat) : ℝ) *
                (2 : ℝ) ^ p2 * m2 ^ p2 * m1 ^ (R - p2) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ R - p2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [snatScaleN_toReal, Nat.sub_eq, choose34_eq_choose (p2 + i) p2 (by omega)]; ring
        rw [ht, hsh]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [G]; split_ifs <;> first | rfl | omega
      rw [hL, hR, Finset.sum_comm]
    have hinv : (1 / 2 : ℝ) ^ R * (2 : ℝ) ^ R = 1 := by rw [← mul_pow]; norm_num
    rw [← hmul2, ← mul_assoc, hinv, one_mul]
  rw [hexp, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hl0 _)
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun p2 hp2 => ?_
  have hp2' : p2 ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
  have hneg : (sumSub0 R p2 Gk).toReal ≤ -1 := isNegSNat_sound _ (hchk R (by omega) p2 (by omega)).1
  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ p2 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hprod_le : (sumSub0 R p2 Gk).toReal * (2 : ℝ) ^ p2 ≤ -1 := by nlinarith
  have hmon_nn : 0 ≤ m2 ^ p2 * m1 ^ (R - p2) := mul_nonneg (pow_nonneg hm2 _) (pow_nonneg hm1 _)
  nlinarith

private lemma subtet1_neg_slice (N : Nat) (hN : N ≤ 34) (Gk : List (List SNat))
    (hchk : checkSubTetNeg N Gk = true)
    {l0 l1 l2 : ℝ} (hl0 : 0 ≤ l0) (_hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (h21 : l2 ≤ l1) :
    (∑ m ∈ Finset.range (N + 1), l2 ^ m *
      ∑ i1 ∈ Finset.range (N + 1 - m), (getTri Gk m i1).toReal * l1 ^ i1 * l0 ^ (N - m - i1)) ≤
    -(∑ R ∈ Finset.range (N + 1), l0 ^ (N - R) * ((1 / 2 : ℝ) ^ R *
      ∑ p1 ∈ Finset.range (R + 1), (l1 - l2) ^ p1 * (2 * l2) ^ (R - p1))) := by
  simp only [checkSubTetNeg, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.add_eq] at hchk
  have hgroup :
      (∑ m ∈ Finset.range (N + 1), l2 ^ m *
        ∑ i1 ∈ Finset.range (N + 1 - m), (getTri Gk m i1).toReal * l1 ^ i1 * l0 ^ (N - m - i1)) =
      ∑ R ∈ Finset.range (N + 1), l0 ^ (N - R) *
        ∑ i1 ∈ Finset.range (R + 1), (getTri Gk (R - i1) i1).toReal * l1 ^ i1 * l2 ^ (R - i1) := by
    let F : Nat → Nat → ℝ := fun i1 R =>
      if i1 ≤ R then (getTri Gk (R - i1) i1).toReal * l1 ^ i1 * l2 ^ (R - i1) * l0 ^ (N - R) else 0
    have hL : (∑ m ∈ Finset.range (N + 1), l2 ^ m *
        ∑ i1 ∈ Finset.range (N + 1 - m), (getTri Gk m i1).toReal * l1 ^ i1 * l0 ^ (N - m - i1)) =
        ∑ i1 ∈ Finset.range (N + 1), ∑ R ∈ Finset.range (N + 1), F i1 R := by
      have hcomm := sum_tri_comm N (fun m i1 => l2 ^ m * ((getTri Gk m i1).toReal * l1 ^ i1 * l0 ^ (N - m - i1)))
      simp_rw [Finset.mul_sum]
      rw [hcomm]
      refine Finset.sum_congr rfl fun i1 hi1 => ?_
      have hi1' : i1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
      have hsh := sum_range_shift_ind i1 (N - i1) (N + 1) (by omega) (fun R =>
        (getTri Gk (R - i1) i1).toReal * l1 ^ i1 * l2 ^ (R - i1) * l0 ^ (N - R))
      have ht : (∑ m ∈ Finset.range (N + 1 - i1), l2 ^ m * ((getTri Gk m i1).toReal * l1 ^ i1 * l0 ^ (N - m - i1))) =
          ∑ m ∈ Finset.range (N - i1 + 1),
            (getTri Gk (i1 + m - i1) i1).toReal * l1 ^ i1 * l2 ^ (i1 + m - i1) * l0 ^ (N - (i1 + m)) := by
        rw [show N + 1 - i1 = N - i1 + 1 by omega]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Nat.add_sub_cancel_left, show N - (i1 + m) = N - m - i1 by omega]; ring
      rw [ht, hsh]
      refine Finset.sum_congr rfl fun R hR => ?_
      have hR' : R ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
      simp only [F]; split_ifs <;> first | rfl | omega
    have hR : (∑ R ∈ Finset.range (N + 1), l0 ^ (N - R) *
        ∑ i1 ∈ Finset.range (R + 1), (getTri Gk (R - i1) i1).toReal * l1 ^ i1 * l2 ^ (R - i1)) =
        ∑ R ∈ Finset.range (N + 1), ∑ i1 ∈ Finset.range (N + 1), F i1 R := by
      refine Finset.sum_congr rfl fun R hR => ?_
      have hR' : R ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : R + 1 ≤ N + 1))]
      · refine Finset.sum_congr rfl fun i1 hi1 => ?_
        have hi1' : i1 ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
        simp only [F, hi1', ↓reduceIte]; ring
      · intro i1 _ hnm
        have : ¬(i1 ≤ R) := by intro h; exact hnm (Finset.mem_range.mpr (by omega))
        simp only [F, this, ↓reduceIte]
    rw [hL, hR, Finset.sum_comm]
  rw [hgroup, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun R hR => ?_
  have hR' : R ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
  set m1 : ℝ := l1 - l2
  set m2 : ℝ := 2 * l2
  have hm1 : 0 ≤ m1 := by simp only [m1]; linarith
  have hm2 : 0 ≤ m2 := by simp only [m2]; linarith
  have hexp :
      (∑ i1 ∈ Finset.range (R + 1), (getTri Gk (R - i1) i1).toReal * l1 ^ i1 * l2 ^ (R - i1)) =
      (1 / 2 : ℝ) ^ R * ∑ p1 ∈ Finset.range (R + 1),
        (sumSub1 R p1 Gk).toReal * (2 : ℝ) ^ p1 * m1 ^ p1 * m2 ^ (R - p1) := by
    have hmul2 : (2 : ℝ) ^ R * (∑ i1 ∈ Finset.range (R + 1), (getTri Gk (R - i1) i1).toReal * l1 ^ i1 * l2 ^ (R - i1)) =
        ∑ p1 ∈ Finset.range (R + 1), (sumSub1 R p1 Gk).toReal * (2 : ℝ) ^ p1 * m1 ^ p1 * m2 ^ (R - p1) := by
      let G : Nat → Nat → ℝ := fun i1 p1 =>
        if p1 ≤ i1 then (getTri Gk (R - i1) i1).toReal * ((Nat.choose i1 p1 : Nat) : ℝ) *
          (2 : ℝ) ^ p1 * m1 ^ p1 * m2 ^ (R - p1) else 0
      have hL : (2 : ℝ) ^ R * (∑ i1 ∈ Finset.range (R + 1), (getTri Gk (R - i1) i1).toReal * l1 ^ i1 * l2 ^ (R - i1)) =
          ∑ i1 ∈ Finset.range (R + 1), ∑ p1 ∈ Finset.range (R + 1), G i1 p1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i1 hi1 => ?_
        have hi1' : i1 ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
        have h2l : (2 : ℝ) ^ R * (l1 ^ i1 * l2 ^ (R - i1)) = (2 * m1 + m2) ^ i1 * m2 ^ (R - i1) := by
          have hl1eq : 2 * l1 = 2 * m1 + m2 := by simp only [m1, m2]; ring
          have hl2eq : 2 * l2 = m2 := by simp only [m2]
          rw [show (2 : ℝ) ^ R = (2 : ℝ) ^ i1 * (2 : ℝ) ^ (R - i1) by rw [← pow_add]; congr 1; omega]
          rw [← hl1eq, ← hl2eq, mul_pow, mul_pow]; ring
        rw [show (2 : ℝ) ^ R * ((getTri Gk (R - i1) i1).toReal * l1 ^ i1 * l2 ^ (R - i1)) =
            (getTri Gk (R - i1) i1).toReal * ((2 : ℝ) ^ R * (l1 ^ i1 * l2 ^ (R - i1))) by ring,
            h2l, add_pow, Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : i1 + 1 ≤ R + 1))]
        · refine Finset.sum_congr rfl fun p1 hp1 => ?_
          have hp1' : p1 ≤ i1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
          simp only [G, hp1', ↓reduceIte]
          rw [mul_pow, show m2 ^ (R - p1) = m2 ^ (i1 - p1) * m2 ^ (R - i1) by rw [← pow_add]; congr 1; omega]
          ring
        · intro p1 _ hnm
          have : ¬(p1 ≤ i1) := by intro h; exact hnm (Finset.mem_range.mpr (by omega))
          simp only [G, this, ↓reduceIte]
      have hR : (∑ p1 ∈ Finset.range (R + 1), (sumSub1 R p1 Gk).toReal * (2 : ℝ) ^ p1 * m1 ^ p1 * m2 ^ (R - p1)) =
          ∑ p1 ∈ Finset.range (R + 1), ∑ i1 ∈ Finset.range (R + 1), G i1 p1 := by
        refine Finset.sum_congr rfl fun p1 hp1 => ?_
        have hp1' : p1 ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
        unfold sumSub1
        rw [snatLoop_toReal, snat_p0_toReal, zero_add, Nat.add_eq, Nat.sub_eq,
            Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        have hsh := sum_range_shift_ind p1 (R - p1) (R + 1) (by omega) (fun i1 =>
          (getTri Gk (R - i1) i1).toReal * ((Nat.choose i1 p1 : Nat) : ℝ) *
            (2 : ℝ) ^ p1 * m1 ^ p1 * m2 ^ (R - p1))
        have ht : (∑ i ∈ Finset.range (R - p1 + 1),
            (snatScaleN (choose34 (p1 + i) p1) (getTri Gk (Nat.sub R (p1 + i)) (p1 + i))).toReal *
              (2 : ℝ) ^ p1 * m1 ^ p1 * m2 ^ (R - p1)) =
            ∑ i ∈ Finset.range (R - p1 + 1),
              (getTri Gk (R - (p1 + i)) (p1 + i)).toReal * ((Nat.choose (p1 + i) p1 : Nat) : ℝ) *
                (2 : ℝ) ^ p1 * m1 ^ p1 * m2 ^ (R - p1) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ R - p1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [snatScaleN_toReal, Nat.sub_eq, choose34_eq_choose (p1 + i) p1 (by omega)]; ring
        rw [ht, hsh]
        refine Finset.sum_congr rfl fun i1 hi1 => ?_
        have hi1' : i1 ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
        simp only [G]; split_ifs <;> first | rfl | omega
      rw [hL, hR, Finset.sum_comm]
    have hinv : (1 / 2 : ℝ) ^ R * (2 : ℝ) ^ R = 1 := by rw [← mul_pow]; norm_num
    rw [← hmul2, ← mul_assoc, hinv, one_mul]
  rw [hexp, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hl0 _)
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun p1 hp1 => ?_
  have hp1' : p1 ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
  have hneg : (sumSub1 R p1 Gk).toReal ≤ -1 := isNegSNat_sound _ (hchk R (by omega) p1 (by omega)).2
  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ p1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hprod_le : (sumSub1 R p1 Gk).toReal * (2 : ℝ) ^ p1 ≤ -1 := by nlinarith
  have hmon_nn : 0 ≤ m1 ^ p1 * m2 ^ (R - p1) := mul_nonneg (pow_nonneg hm1 _) (pow_nonneg hm2 _)
  nlinarith


private lemma sum_pow34_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 1) : 0 < a ^ 34 + b ^ 34 + c ^ 34 + d ^ 34 := by
  have hp0 : 0 ≤ a ^ 34 := pow_nonneg ha 34
  have hp1 : 0 ≤ b ^ 34 := pow_nonneg hb 34
  have hp2 : 0 ≤ c ^ 34 := pow_nonneg hc 34
  have hp3 : 0 ≤ d ^ 34 := pow_nonneg hd 34
  by_cases h0 : 0 < a
  · have := pow_pos h0 34; linarith
  · by_cases h1 : 0 < b
    · have := pow_pos h1 34; linarith
    · by_cases h2 : 0 < c
      · have := pow_pos h2 34; linarith
      · have h3 : 0 < d := by linarith
        have := pow_pos h3 34; linarith

private lemma neg_of_subtet_tail {g0 g1 gt S0 a b c d : ℝ}
    (hg0 : g0 ≤ -S0) (hS0 : a + ((1 / 2 : ℝ) ^ 34) * (b + c) ≤ S0)
    (hg1 : g1 ≤ 0) (hgt : gt ≤ -d)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (hd : 0 ≤ d) (hs : a + b + c + d > 0) :
    g0 + g1 + gt < 0 := by
  have heps : (0 : ℝ) < (1 / 2 : ℝ) ^ 34 := by positivity
  have heps1 : (1 / 2 : ℝ) ^ 34 ≤ 1 := by norm_num
  have h1 : (1 / 2 : ℝ) ^ 34 * a ≤ a := by nlinarith
  have h2 : (1 / 2 : ℝ) ^ 34 * d ≤ d := by nlinarith
  have hpos : 0 < (1 / 2 : ℝ) ^ 34 * (a + b + c + d) := mul_pos heps hs
  linarith

private lemma subtet_pos_lb {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 34 + (1 / 2 : ℝ) ^ 34 * (b ^ 34 + c ^ 34) ≤
    ∑ R ∈ Finset.range 35, a ^ (34 - R) * ((1 / 2 : ℝ) ^ R *
      ∑ p ∈ Finset.range (R + 1), b ^ p * c ^ (R - p)) := by
  let tR : Nat → ℝ := fun R => a ^ (34 - R) * ((1 / 2 : ℝ) ^ R *
    ∑ p ∈ Finset.range (R + 1), b ^ p * c ^ (R - p))
  have htR_nn : ∀ R ∈ Finset.range 35, 0 ≤ tR R := fun R _ =>
    mul_nonneg (pow_nonneg ha _) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun p _ => mul_nonneg (pow_nonneg hb _) (pow_nonneg hc _)))
  have hsub : ({0, 34} : Finset Nat) ⊆ Finset.range 35 := by decide +kernel
  have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := tR) hsub (fun R hR _ => htR_nn R hR)
  rw [Finset.sum_pair (by decide +kernel : (0 : Nat) ≠ 34)] at hpair
  have ht0 : tR 0 = a ^ 34 := by simp [tR]
  have ht34_ge : (1 / 2 : ℝ) ^ 34 * (b ^ 34 + c ^ 34) ≤ tR 34 := by
    simp only [tR, Nat.sub_self, pow_zero, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let tP : Nat → ℝ := fun p => b ^ p * c ^ (34 - p)
    have hpp := Finset.sum_le_sum_of_subset_of_nonneg (f := tP) hsub (fun p _ _ =>
      mul_nonneg (pow_nonneg hb _) (pow_nonneg hc _))
    rw [Finset.sum_pair (by decide +kernel : (0 : Nat) ≠ 34)] at hpp
    simpa [tP, add_comm] using hpp
  exact le_trans (add_le_add (le_of_eq ht0.symm) ht34_ge) hpair

theorem chart2_neg_of_split_cert
    (H : List (List (List SNat))) (hHlen : H.length = 18)
    (hH : ∀ d ∈ Finset.range 18, checkHSlice d (H.getD d []) = true)
    (M1 : Nat → List (List SNat))
    (hM1 : ∀ m ∈ Finset.range 35, checkM1Slice H m (M1 m) = true)
    (Gk0 Gk1 : List (List SNat))
    (hG : ∀ m ∈ Finset.range 35,
      checkGSliceWithSplit m (computeGFromM1 (34 - m) (M1 m)) (Gk0.getD m []) (Gk1.getD m []) = true)
    (hSub0 : checkSubTetNeg 34 Gk0 = true)
    (hSub1 : checkSubTetNeg 33 Gk1 = true)
    {y0 y1 y2 : ℝ} (_hy2 : 0 ≤ y2) (hy12 : y2 ≤ y1) (hy01 : y1 ≤ y0)
    (hbelow : y0 ≤ (21 : ℝ) / 10) (hsum : (21 : ℝ) / 5 ≤ y0 + y1 + y2) :
    P_monom_scaled y0 y1 y2 < 0 := by
  set l0 : ℝ := (10 * (y0 + y1 + y2) - 42) / 21
  set l1 : ℝ := (21 - 10 * y0) / 7
  set l2 : ℝ := 10 * (y1 - y2) / 21
  set l3 : ℝ := 20 * (y0 - y1) / 21
  have hl0 : 0 ≤ l0 := by simp only [l0]; linarith
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl3 : 0 ≤ l3 := by simp only [l3]; linarith
  have hlsum : l0 + l1 + l2 + l3 = 1 := by simp only [l0, l1, l2, l3]; ring
  set U : ℝ := l0 + l1
  set W : ℝ := U + l3
  set X : ℝ := 6 * l0 + 4 * l1
  set A : ℝ := X + 3 * l3
  set B : ℝ := 6 * l2
  set C : ℝ := 3 * l3
  have hWl2 : W + l2 = 1 := by simp only [W, U]; linarith
  have hy0_eq : 20 * y0 = 7 * (A + B + C) := by simp only [A, B, C, X, l0, l1, l2, l3]; ring
  have hy1_eq : 20 * y1 = 7 * (A + B) := by simp only [A, B, X, l0, l1, l2, l3]; ring
  have hy2_eq : 20 * y2 = 7 * A := by simp only [A, X, l0, l1, l3]; ring
  have h20P : (20 : ℝ) ^ 34 * P_monom_scaled y0 y1 y2 =
      (flatMonoms.map fun (c, a, b, k) =>
        c.toReal * (7 : ℝ) ^ (2 * (a + b + k)) * (20 : ℝ) ^ (34 - 2 * (a + b + k)) *
          ((A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k))).sum := by
    rw [← flatMonoms_eval_eq y0 y1 y2]
    have hmul_sum : ∀ (l : List (SNat × Nat × Nat × Nat)),
        (∀ t ∈ l, t.2.1 + t.2.2.1 + t.2.2.2 ≤ 17) →
        (20 : ℝ) ^ 34 * (l.map fun (c, a, b, k) => c.toReal * (y0 ^ 2) ^ a * (y1 ^ 2) ^ b * (y2 ^ 2) ^ k).sum =
        (l.map fun (c, a, b, k) =>
          c.toReal * (7 : ℝ) ^ (2 * (a + b + k)) * (20 : ℝ) ^ (34 - 2 * (a + b + k)) *
            ((A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons t rest ih =>
        rcases t with ⟨c, a, b, k⟩
        have habk : a + b + k ≤ 17 := hl (c, a, b, k) List.mem_cons_self
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add,
            ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
        congr 1; dsimp only
        have h20_split : (20 : ℝ) ^ 34 = (20 : ℝ) ^ (34 - 2 * (a + b + k)) *
            ((20 : ℝ) ^ (2 * a) * (20 : ℝ) ^ (2 * b) * (20 : ℝ) ^ (2 * k)) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have h7_split : (7 : ℝ) ^ (2 * (a + b + k)) =
            (7 : ℝ) ^ (2 * a) * (7 : ℝ) ^ (2 * b) * (7 : ℝ) ^ (2 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [h20_split, h7_split, ← pow_mul, ← pow_mul, ← pow_mul]
        calc (20 : ℝ) ^ (34 - 2 * (a + b + k)) * ((20 : ℝ) ^ (2 * a) * (20 : ℝ) ^ (2 * b) * (20 : ℝ) ^ (2 * k)) *
              (c.toReal * y0 ^ (2 * a) * y1 ^ (2 * b) * y2 ^ (2 * k))
            = c.toReal * (20 : ℝ) ^ (34 - 2 * (a + b + k)) *
                ((20 * y0) ^ (2 * a) * (20 * y1) ^ (2 * b) * (20 * y2) ^ (2 * k)) := by
              rw [mul_pow, mul_pow, mul_pow]; ring
          _ = c.toReal * (20 : ℝ) ^ (34 - 2 * (a + b + k)) *
                ((7 * (A + B + C)) ^ (2 * a) * (7 * (A + B)) ^ (2 * b) * (7 * A) ^ (2 * k)) := by
              rw [hy0_eq, hy1_eq, hy2_eq]
          _ = c.toReal * ((7 : ℝ) ^ (2 * a) * (7 : ℝ) ^ (2 * b) * (7 : ℝ) ^ (2 * k)) *
                (20 : ℝ) ^ (34 - 2 * (a + b + k)) *
                ((A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k)) := by
              rw [mul_pow, mul_pow, mul_pow]; ring
    exact hmul_sum flatMonoms flatMonoms_deg17
  let Gf : Nat → Nat → Nat → ℝ := fun k3 m i1 =>
    (getTri (computeGFromM1 (34 - m) (M1 m)) k3 i1).toReal
  have hpoly_eq :
      (20 : ℝ) ^ 34 * P_monom_scaled y0 y1 y2 =
      ∑ k3 ∈ Finset.range 35, l3 ^ k3 *
        ∑ m ∈ Finset.range (35 - k3), l2 ^ m *
          ∑ i1 ∈ Finset.range (35 - k3 - m), Gf k3 m i1 * l1 ^ i1 * l0 ^ (34 - k3 - m - i1) := by
    rw [h20P, ← stage1_H_sound H hH A B C W l2 hWl2]
    rw [stage2_M1_sound H hHlen M1 hM1 A C W l2]
    have hpass :
        (∑ m ∈ Finset.range 35, l2 ^ m *
          ∑ j0 ∈ Finset.range (35 - m), ∑ j2 ∈ Finset.range (35 - m - j0),
            (getTri (M1 m) j0 j2).toReal * A ^ j0 * C ^ j2 * W ^ (34 - m - j0 - j2)) =
        ∑ m ∈ Finset.range 35, ∑ k3 ∈ Finset.range (35 - m),
          l2 ^ m * (l3 ^ k3 * ∑ i1 ∈ Finset.range (35 - m - k3),
            Gf k3 m i1 * l1 ^ i1 * l0 ^ (34 - m - k3 - i1)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≤ 34 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hrem : 34 - m ≤ 34 := by omega
      rw [show 35 - m = (34 - m) + 1 by omega]
      rw [stage3_computeM2_sound (34 - m) hrem (M1 m) X l3 W]
      rw [stage4_computeM3_sound (34 - m) hrem (computeM2 (34 - m) (M1 m)) X U l3]
      rw [stage5_computeG_eq (34 - m) hrem (M1 m) l0 l1 l3]
      rw [Finset.mul_sum]
    rw [hpass]
    rw [show (∑ m ∈ Finset.range 35, ∑ k3 ∈ Finset.range (35 - m),
          l2 ^ m * (l3 ^ k3 * ∑ i1 ∈ Finset.range (35 - m - k3),
            Gf k3 m i1 * l1 ^ i1 * l0 ^ (34 - m - k3 - i1))) =
        ∑ k3 ∈ Finset.range 35, ∑ m ∈ Finset.range (35 - k3),
          l2 ^ m * (l3 ^ k3 * ∑ i1 ∈ Finset.range (35 - m - k3),
            Gf k3 m i1 * l1 ^ i1 * l0 ^ (34 - m - k3 - i1)) by
      exact sum_tri_comm 34 (fun m k3 =>
        l2 ^ m * (l3 ^ k3 * ∑ i1 ∈ Finset.range (35 - m - k3),
          Gf k3 m i1 * l1 ^ i1 * l0 ^ (34 - m - k3 - i1)))]
    refine Finset.sum_congr rfl fun k3 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have he1 : 35 - m - k3 = 35 - k3 - m := by omega
    have he2 : ∀ i1, 34 - m - k3 - i1 = 34 - k3 - m - i1 := fun i1 => by omega
    rw [he1]; simp_rw [he2]; ring
  have hGk0_eq : ∀ m ∈ Finset.range 35, ∀ i1 ∈ Finset.range (35 - m),
      Gf 0 m i1 = (getTri Gk0 m i1).toReal := by
    intro m hm i1 hi1
    have hm' : m ≤ 34 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hi1' : i1 ≤ 34 - m := by have := Finset.mem_range.mp hi1; omega
    have hg := hG m hm
    simp only [checkGSliceWithSplit, List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at hg
    have h0 := hg 0 (by omega)
    simp only [Nat.beq_refl, ↓reduceIte, List.all_eq_true, List.mem_range] at h0
    exact snatEqC2_sound _ _ (h0 i1 (by omega))
  have hGk1_eq : ∀ m ∈ Finset.range 34, ∀ i1 ∈ Finset.range (34 - m),
      Gf 1 m i1 = (getTri Gk1 m i1).toReal := by
    intro m hm i1 hi1
    have hm' : m ≤ 33 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hi1' : i1 ≤ 33 - m := by have := Finset.mem_range.mp hi1; omega
    have hg := hG m (Finset.mem_range.mpr (by omega))
    simp only [checkGSliceWithSplit, List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at hg
    have h1 := hg 1 (by omega)
    simp only [show Nat.beq 1 0 = false by rfl, Nat.beq_refl, Bool.false_eq_true, ↓reduceIte,
      List.all_eq_true, List.mem_range] at h1
    exact snatEqC2_sound _ _ (h1 i1 (by omega))
  have hGge2_neg : ∀ k3 ∈ Finset.range 35, 2 ≤ k3 →
      ∀ m ∈ Finset.range (35 - k3), ∀ i1 ∈ Finset.range (35 - k3 - m),
      Gf k3 m i1 ≤ -1 := by
    intro k3 hk3 hk2 m hm i1 hi1
    have hk3' : k3 ≤ 34 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk3)
    have hm' : m ≤ 34 - k3 := by have := Finset.mem_range.mp hm; omega
    have hi1' : i1 ≤ 34 - k3 - m := by have := Finset.mem_range.mp hi1; omega
    have hg := hG m (Finset.mem_range.mpr (by omega))
    simp only [checkGSliceWithSplit, List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at hg
    have hbranch := hg k3 (by omega)
    have hb0 : Nat.beq k3 0 = false := by cases hc : Nat.beq k3 0 <;> [rfl; (exfalso; have := Nat.beq_eq.mp hc; omega)]
    have hb1 : Nat.beq k3 1 = false := by cases hc : Nat.beq k3 1 <;> [rfl; (exfalso; have := Nat.beq_eq.mp hc; omega)]
    simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hbranch
    exact isNegSNat_sound _ (hbranch i1 (by omega))
  have htail_le :
      (∑ k3 ∈ Finset.Ico 2 35, l3 ^ k3 *
        ∑ m ∈ Finset.range (35 - k3), l2 ^ m *
          ∑ i1 ∈ Finset.range (35 - k3 - m), Gf k3 m i1 * l1 ^ i1 * l0 ^ (34 - k3 - m - i1)) ≤ -(l3 ^ 34) := by
    have h34_mem : (34 : Nat) ∈ Finset.Ico 2 35 := by simp
    have hnonpos : ∀ k3 ∈ Finset.Ico 2 35,
        l3 ^ k3 * (∑ m ∈ Finset.range (35 - k3), l2 ^ m *
          ∑ i1 ∈ Finset.range (35 - k3 - m), Gf k3 m i1 * l1 ^ i1 * l0 ^ (34 - k3 - m - i1)) ≤
        if k3 = 34 then -(l3 ^ 34) else 0 := by
      intro k3 hk3
      have hk3_lo : 2 ≤ k3 := (Finset.mem_Ico.mp hk3).1
      have hk3_hi : k3 < 35 := (Finset.mem_Ico.mp hk3).2
      have hterm_le : ∀ m ∈ Finset.range (35 - k3), ∀ i1 ∈ Finset.range (35 - k3 - m),
          Gf k3 m i1 * l1 ^ i1 * l0 ^ (34 - k3 - m - i1) ≤ -(l1 ^ i1 * l0 ^ (34 - k3 - m - i1)) := by
        intro m hm i1 hi1
        have hgn := hGge2_neg k3 (Finset.mem_range.mpr hk3_hi) hk3_lo m hm i1 hi1
        have hmn := mul_nonneg (pow_nonneg hl1 i1) (pow_nonneg hl0 (34 - k3 - m - i1))
        nlinarith
      by_cases heq : k3 = 34
      · subst heq
        simp only [↓reduceIte]
        have hm0 : (0 : Nat) ∈ Finset.range 1 := by simp
        have hi0 : (0 : Nat) ∈ Finset.range 1 := by simp
        have hval := hterm_le 0 hm0 0 hi0
        simp only [show 35 - 34 = 1 by rfl,
          Finset.sum_range_one, pow_zero, one_mul, mul_one, show 34 - 34 - 0 - 0 = 0 by rfl] at hval ⊢
        nlinarith [pow_nonneg hl3 34]
      · simp only [heq, ↓reduceIte]
        refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hl3 _) (Finset.sum_nonpos fun m hm =>
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hl2 _) (Finset.sum_nonpos fun i1 hi1 => ?_))
        have hval := hterm_le m hm i1 hi1
        have hmn := mul_nonneg (pow_nonneg hl1 i1) (pow_nonneg hl0 (34 - k3 - m - i1))
        linarith
    calc _ ≤ ∑ k3 ∈ Finset.Ico 2 35, (if k3 = 34 then -(l3 ^ 34) else 0) := Finset.sum_le_sum hnonpos
      _ = -(l3 ^ 34) := by simp [h34_mem]
  have hsplit35 : ∀ f : Nat → ℝ,
      ∑ k3 ∈ Finset.range 35, f k3 = f 0 + f 1 + ∑ k3 ∈ Finset.Ico 2 35, f k3 := by
    intro f
    have h1 : Finset.range 35 = insert 0 (insert 1 (Finset.Ico 2 35)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hk0_eq :
      (l3 ^ 0 * ∑ m ∈ Finset.range 35, l2 ^ m * ∑ i1 ∈ Finset.range (35 - m), Gf 0 m i1 * l1 ^ i1 * l0 ^ (34 - m - i1)) =
      ∑ m ∈ Finset.range 35, l2 ^ m * ∑ i1 ∈ Finset.range (35 - m), (getTri Gk0 m i1).toReal * l1 ^ i1 * l0 ^ (34 - m - i1) := by
    rw [pow_zero, one_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1; refine Finset.sum_congr rfl fun i1 hi1 => ?_
    rw [hGk0_eq m hm i1 hi1]
  have hk1_eq :
      (l3 ^ 1 * ∑ m ∈ Finset.range 34, l2 ^ m * ∑ i1 ∈ Finset.range (34 - m), Gf 1 m i1 * l1 ^ i1 * l0 ^ (33 - m - i1)) =
      l3 * ∑ m ∈ Finset.range 34, l2 ^ m * ∑ i1 ∈ Finset.range (34 - m), (getTri Gk1 m i1).toReal * l1 ^ i1 * l0 ^ (33 - m - i1) := by
    rw [pow_one]; congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1; refine Finset.sum_congr rfl fun i1 hi1 => ?_
    rw [hGk1_eq m hm i1 hi1]
  have h20P_neg : (20 : ℝ) ^ 34 * P_monom_scaled y0 y1 y2 < 0 := by
    rw [hpoly_eq, hsplit35]
    simp only [Nat.sub_zero, show (35 : Nat) - 1 = 34 by rfl, show (34 : Nat) - 1 = 33 by rfl]
    rw [hk0_eq, hk1_eq]
    by_cases h12 : l1 ≤ l2
    · have h0 := subtet0_neg_slice 34 (le_refl 34) Gk0 hSub0 hl0 hl1 hl2 h12
      have h0_pos := subtet_pos_lb hl0 (by linarith : 0 ≤ l2 - l1) (by linarith : 0 ≤ 2 * l1)
      have h1_nn : 0 ≤ ∑ R ∈ Finset.range 34, l0 ^ (33 - R) * ((1 / 2 : ℝ) ^ R *
          ∑ p2 ∈ Finset.range (R + 1), (l2 - l1) ^ p2 * (2 * l1) ^ (R - p2)) :=
        Finset.sum_nonneg fun R _ => mul_nonneg (pow_nonneg hl0 _) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun p2 _ => mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)))
      have h1_le : l3 * ∑ m ∈ Finset.range 34, l2 ^ m * ∑ i1 ∈ Finset.range (34 - m),
          (getTri Gk1 m i1).toReal * l1 ^ i1 * l0 ^ (33 - m - i1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hl3 (le_trans (subtet0_neg_slice 33 (by omega) Gk1 hSub1 hl0 hl1 hl2 h12) (neg_nonpos.mpr h1_nn))
      have hsum_pos : 0 < l0 ^ 34 + (l2 - l1) ^ 34 + (2 * l1) ^ 34 + l3 ^ 34 :=
        sum_pow34_pos hl0 (by linarith) (by linarith) hl3 (by linarith)
      exact neg_of_subtet_tail h0 h0_pos h1_le htail_le
        (pow_nonneg hl0 34) (pow_nonneg (by linarith) 34) (pow_nonneg (by linarith) 34) (pow_nonneg hl3 34)
        hsum_pos
    · have h21 : l2 ≤ l1 := le_of_not_ge h12
      have h0 := subtet1_neg_slice 34 (le_refl 34) Gk0 hSub0 hl0 hl1 hl2 h21
      have h0_pos := subtet_pos_lb hl0 (by linarith : 0 ≤ l1 - l2) (by linarith : 0 ≤ 2 * l2)
      have h1_nn : 0 ≤ ∑ R ∈ Finset.range 34, l0 ^ (33 - R) * ((1 / 2 : ℝ) ^ R *
          ∑ p1 ∈ Finset.range (R + 1), (l1 - l2) ^ p1 * (2 * l2) ^ (R - p1)) :=
        Finset.sum_nonneg fun R _ => mul_nonneg (pow_nonneg hl0 _) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun p1 _ => mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)))
      have h1_le : l3 * ∑ m ∈ Finset.range 34, l2 ^ m * ∑ i1 ∈ Finset.range (34 - m),
          (getTri Gk1 m i1).toReal * l1 ^ i1 * l0 ^ (33 - m - i1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hl3 (le_trans (subtet1_neg_slice 33 (by omega) Gk1 hSub1 hl0 hl1 hl2 h21) (neg_nonpos.mpr h1_nn))
      have hsum_pos : 0 < l0 ^ 34 + (l1 - l2) ^ 34 + (2 * l2) ^ 34 + l3 ^ 34 :=
        sum_pow34_pos hl0 (by linarith) (by linarith) hl3 (by linarith)
      exact neg_of_subtet_tail h0 h0_pos h1_le htail_le
        (pow_nonneg hl0 34) (pow_nonneg (by linarith) 34) (pow_nonneg (by linarith) 34) (pow_nonneg hl3 34)
        hsum_pos
  have h20_pos : (0 : ℝ) < (20 : ℝ) ^ 34 := by positivity
  exact (mul_neg_iff.mp h20P_neg).resolve_right (fun h => not_lt.mpr h20_pos.le h.1) |>.2

end Tet
