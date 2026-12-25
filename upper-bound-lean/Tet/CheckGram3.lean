module

public import Tet.CholeskyNat
public import Tet.GramW
public import Tet.WitnessData

@[expose] public section

namespace Tet

def W_KRON_3 : Nat := 748288838313422294120286634350736906063837462003712

theorem chk_gram_2_0 : snatEq (evalGramScaledInt W_KRON_3 2 0) (evalQHGramInt W_KRON_3 2 0) = true := by decide +kernel
theorem chk_gram_8_0 : snatEq (evalGramScaledInt W_KRON_3 8 0) (evalQHGramInt W_KRON_3 8 0) = true := by decide +kernel
theorem chk_gram_6_1 : snatEq (evalGramScaledInt W_KRON_3 6 1) (evalQHGramInt W_KRON_3 6 1) = true := by decide +kernel
theorem chk_gram_5_2 : snatEq (evalGramScaledInt W_KRON_3 5 2) (evalQHGramInt W_KRON_3 5 2) = true := by decide +kernel
theorem chk_gram_6_3 : snatEq (evalGramScaledInt W_KRON_3 6 3) (evalQHGramInt W_KRON_3 6 3) = true := by decide +kernel
theorem chk_gram_6_5 : snatEq (evalGramScaledInt W_KRON_3 6 5) (evalQHGramInt W_KRON_3 6 5) = true := by decide +kernel

end Tet
