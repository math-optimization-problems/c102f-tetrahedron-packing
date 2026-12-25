module

public import Tet.CholeskyNat
public import Tet.GramW
public import Tet.WitnessData
import Tet.PackingBound

@[expose] public section

namespace Tet

def W_KRON_2 : Nat := 748288838313422294120286634350736906063837462003712

theorem chk_gram_1_0 : snatEq (evalGramScaledInt W_KRON_2 1 0) (evalQHGramInt W_KRON_2 1 0) = true := by decide +kernel
theorem chk_gram_7_0 : snatEq (evalGramScaledInt W_KRON_2 7 0) (evalQHGramInt W_KRON_2 7 0) = true := by decide +kernel
theorem chk_gram_5_1 : snatEq (evalGramScaledInt W_KRON_2 5 1) (evalQHGramInt W_KRON_2 5 1) = true := by decide +kernel
theorem chk_gram_4_2 : snatEq (evalGramScaledInt W_KRON_2 4 2) (evalQHGramInt W_KRON_2 4 2) = true := by decide +kernel
theorem chk_gram_5_3 : snatEq (evalGramScaledInt W_KRON_2 5 3) (evalQHGramInt W_KRON_2 5 3) = true := by decide +kernel
theorem chk_gram_5_5 : snatEq (evalGramScaledInt W_KRON_2 5 5) (evalQHGramInt W_KRON_2 5 5) = true := by decide +kernel

end Tet
