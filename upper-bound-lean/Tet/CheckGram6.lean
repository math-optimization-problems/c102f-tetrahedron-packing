module

public import Tet.CholeskyNat
public import Tet.GramW
public import Tet.WitnessData
import Tet.CheckGram1

@[expose] public section

namespace Tet

def W_KRON_6 : Nat := 748288838313422294120286634350736906063837462003712

theorem chk_gram_5_0 : snatEq (evalGramScaledInt W_KRON_6 5 0) (evalQHGramInt W_KRON_6 5 0) = true := by decide +kernel
theorem chk_gram_3_1 : snatEq (evalGramScaledInt W_KRON_6 3 1) (evalQHGramInt W_KRON_6 3 1) = true := by decide +kernel
theorem chk_gram_2_2 : snatEq (evalGramScaledInt W_KRON_6 2 2) (evalQHGramInt W_KRON_6 2 2) = true := by decide +kernel
theorem chk_gram_3_3 : snatEq (evalGramScaledInt W_KRON_6 3 3) (evalQHGramInt W_KRON_6 3 3) = true := by decide +kernel
theorem chk_gram_5_4 : snatEq (evalGramScaledInt W_KRON_6 5 4) (evalQHGramInt W_KRON_6 5 4) = true := by decide +kernel

end Tet
