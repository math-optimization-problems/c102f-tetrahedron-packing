module

public import Tet.CholeskyNat
public import Tet.GramW
public import Tet.WitnessData
import Tet.CheckGram3

@[expose] public section

namespace Tet

def W_KRON_4 : Nat := 748288838313422294120286634350736906063837462003712

theorem chk_gram_3_0 : snatEq (evalGramScaledInt W_KRON_4 3 0) (evalQHGramInt W_KRON_4 3 0) = true := by decide +kernel
theorem chk_gram_1_1 : snatEq (evalGramScaledInt W_KRON_4 1 1) (evalQHGramInt W_KRON_4 1 1) = true := by decide +kernel
theorem chk_gram_7_1 : snatEq (evalGramScaledInt W_KRON_4 7 1) (evalQHGramInt W_KRON_4 7 1) = true := by decide +kernel
theorem chk_gram_6_2 : snatEq (evalGramScaledInt W_KRON_4 6 2) (evalQHGramInt W_KRON_4 6 2) = true := by decide +kernel
theorem chk_gram_7_3 : snatEq (evalGramScaledInt W_KRON_4 7 3) (evalQHGramInt W_KRON_4 7 3) = true := by decide +kernel

end Tet
