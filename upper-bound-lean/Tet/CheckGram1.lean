module

public import Tet.CholeskyNat
public import Tet.GramW
public import Tet.WitnessData

@[expose] public section

namespace Tet

def W_KRON_1 : Nat := 748288838313422294120286634350736906063837462003712

theorem chk_gram_0_0 : snatEq (evalGramScaledInt W_KRON_1 0 0) (evalQHGramInt W_KRON_1 0 0) = true := by decide +kernel
theorem chk_gram_6_0 : snatEq (evalGramScaledInt W_KRON_1 6 0) (evalQHGramInt W_KRON_1 6 0) = true := by decide +kernel
theorem chk_gram_4_1 : snatEq (evalGramScaledInt W_KRON_1 4 1) (evalQHGramInt W_KRON_1 4 1) = true := by decide +kernel
theorem chk_gram_3_2 : snatEq (evalGramScaledInt W_KRON_1 3 2) (evalQHGramInt W_KRON_1 3 2) = true := by decide +kernel
theorem chk_gram_4_3 : snatEq (evalGramScaledInt W_KRON_1 4 3) (evalQHGramInt W_KRON_1 4 3) = true := by decide +kernel
theorem chk_gram_6_4 : snatEq (evalGramScaledInt W_KRON_1 6 4) (evalQHGramInt W_KRON_1 6 4) = true := by decide +kernel

end Tet
