module

public import Tet.CholeskyNat
public import Tet.GramW
public import Tet.WitnessData
import Tet.CheckGram2

@[expose] public section

namespace Tet

def W_KRON_5 : Nat := 748288838313422294120286634350736906063837462003712

theorem chk_gram_4_0 : snatEq (evalGramScaledInt W_KRON_5 4 0) (evalQHGramInt W_KRON_5 4 0) = true := by decide +kernel
theorem chk_gram_2_1 : snatEq (evalGramScaledInt W_KRON_5 2 1) (evalQHGramInt W_KRON_5 2 1) = true := by decide +kernel
theorem chk_gram_8_1 : snatEq (evalGramScaledInt W_KRON_5 8 1) (evalQHGramInt W_KRON_5 8 1) = true := by decide +kernel
theorem chk_gram_7_2 : snatEq (evalGramScaledInt W_KRON_5 7 2) (evalQHGramInt W_KRON_5 7 2) = true := by decide +kernel
theorem chk_gram_4_4 : snatEq (evalGramScaledInt W_KRON_5 4 4) (evalQHGramInt W_KRON_5 4 4) = true := by decide +kernel

end Tet
