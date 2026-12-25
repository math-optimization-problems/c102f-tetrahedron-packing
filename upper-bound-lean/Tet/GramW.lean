module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Tet.CholeskyNat
public import Tet.GramCore
public import Tet.CertW1
public import Tet.CertW2
public import Tet.CertW3
public import Tet.CertW4
public import Tet.CertW5
public import Tet.CertW6
public import Tet.CertW7
public import Tet.CertW8
public import Tet.CertW9
public import Tet.CertW10

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


@[expose] public section

namespace Tet

open scoped BigOperators

def B_A1g_0 : List (List BasisTerm) :=
[
  [(SNat.p 1, 0, 0, 0)],
  [(SNat.p 1, 2, 0, 0), (SNat.p 1, 0, 2, 0), (SNat.p 1, 0, 0, 2)],
  [(SNat.p 1, 4, 0, 0), (SNat.p 1, 0, 4, 0), (SNat.p 1, 0, 0, 4)],
  [(SNat.p 1, 0, 2, 2), (SNat.p 1, 2, 0, 2), (SNat.p 1, 2, 2, 0)],
  [(SNat.p 1, 6, 0, 0), (SNat.p 1, 0, 6, 0), (SNat.p 1, 0, 0, 6)],
  [(SNat.p 1, 4, 2, 0), (SNat.p 1, 4, 0, 2), (SNat.p 1, 2, 4, 0), (SNat.p 1, 0, 4, 2), (SNat.p 1, 2, 0, 4), (SNat.p 1, 0, 2, 4)],
  [(SNat.p 1, 2, 2, 2)],
  [(SNat.p 1, 8, 0, 0), (SNat.p 1, 0, 8, 0), (SNat.p 1, 0, 0, 8)],
  [(SNat.p 1, 6, 2, 0), (SNat.p 1, 6, 0, 2), (SNat.p 1, 2, 6, 0), (SNat.p 1, 0, 6, 2), (SNat.p 1, 2, 0, 6), (SNat.p 1, 0, 2, 6)],
  [(SNat.p 1, 0, 4, 4), (SNat.p 1, 4, 0, 4), (SNat.p 1, 4, 4, 0)],
  [(SNat.p 1, 4, 2, 2), (SNat.p 1, 2, 4, 2), (SNat.p 1, 2, 2, 4)],
  [(SNat.p 1, 10, 0, 0), (SNat.p 1, 0, 10, 0), (SNat.p 1, 0, 0, 10)],
  [(SNat.p 1, 8, 2, 0), (SNat.p 1, 8, 0, 2), (SNat.p 1, 2, 8, 0), (SNat.p 1, 0, 8, 2), (SNat.p 1, 2, 0, 8), (SNat.p 1, 0, 2, 8)],
  [(SNat.p 1, 6, 4, 0), (SNat.p 1, 6, 0, 4), (SNat.p 1, 4, 6, 0), (SNat.p 1, 0, 6, 4), (SNat.p 1, 4, 0, 6), (SNat.p 1, 0, 4, 6)],
  [(SNat.p 1, 6, 2, 2), (SNat.p 1, 2, 6, 2), (SNat.p 1, 2, 2, 6)],
  [(SNat.p 1, 2, 4, 4), (SNat.p 1, 4, 2, 4), (SNat.p 1, 4, 4, 2)],
  [(SNat.p 1, 12, 0, 0), (SNat.p 1, 0, 12, 0), (SNat.p 1, 0, 0, 12)],
  [(SNat.p 1, 10, 2, 0), (SNat.p 1, 10, 0, 2), (SNat.p 1, 2, 10, 0), (SNat.p 1, 0, 10, 2), (SNat.p 1, 2, 0, 10), (SNat.p 1, 0, 2, 10)],
  [(SNat.p 1, 8, 4, 0), (SNat.p 1, 8, 0, 4), (SNat.p 1, 4, 8, 0), (SNat.p 1, 0, 8, 4), (SNat.p 1, 4, 0, 8), (SNat.p 1, 0, 4, 8)],
  [(SNat.p 1, 8, 2, 2), (SNat.p 1, 2, 8, 2), (SNat.p 1, 2, 2, 8)],
  [(SNat.p 1, 0, 6, 6), (SNat.p 1, 6, 0, 6), (SNat.p 1, 6, 6, 0)],
  [(SNat.p 1, 6, 4, 2), (SNat.p 1, 6, 2, 4), (SNat.p 1, 4, 6, 2), (SNat.p 1, 2, 6, 4), (SNat.p 1, 4, 2, 6), (SNat.p 1, 2, 4, 6)],
  [(SNat.p 1, 4, 4, 4)],
  [(SNat.p 1, 14, 0, 0), (SNat.p 1, 0, 14, 0), (SNat.p 1, 0, 0, 14)],
  [(SNat.p 1, 12, 2, 0), (SNat.p 1, 12, 0, 2), (SNat.p 1, 2, 12, 0), (SNat.p 1, 0, 12, 2), (SNat.p 1, 2, 0, 12), (SNat.p 1, 0, 2, 12)],
  [(SNat.p 1, 10, 4, 0), (SNat.p 1, 10, 0, 4), (SNat.p 1, 4, 10, 0), (SNat.p 1, 0, 10, 4), (SNat.p 1, 4, 0, 10), (SNat.p 1, 0, 4, 10)],
  [(SNat.p 1, 10, 2, 2), (SNat.p 1, 2, 10, 2), (SNat.p 1, 2, 2, 10)],
  [(SNat.p 1, 8, 6, 0), (SNat.p 1, 8, 0, 6), (SNat.p 1, 6, 8, 0), (SNat.p 1, 0, 8, 6), (SNat.p 1, 6, 0, 8), (SNat.p 1, 0, 6, 8)],
  [(SNat.p 1, 8, 4, 2), (SNat.p 1, 8, 2, 4), (SNat.p 1, 4, 8, 2), (SNat.p 1, 2, 8, 4), (SNat.p 1, 4, 2, 8), (SNat.p 1, 2, 4, 8)],
  [(SNat.p 1, 2, 6, 6), (SNat.p 1, 6, 2, 6), (SNat.p 1, 6, 6, 2)],
  [(SNat.p 1, 6, 4, 4), (SNat.p 1, 4, 6, 4), (SNat.p 1, 4, 4, 6)],
  [(SNat.p 1, 16, 0, 0), (SNat.p 1, 0, 16, 0), (SNat.p 1, 0, 0, 16)],
  [(SNat.p 1, 14, 2, 0), (SNat.p 1, 14, 0, 2), (SNat.p 1, 2, 14, 0), (SNat.p 1, 0, 14, 2), (SNat.p 1, 2, 0, 14), (SNat.p 1, 0, 2, 14)],
  [(SNat.p 1, 12, 4, 0), (SNat.p 1, 12, 0, 4), (SNat.p 1, 4, 12, 0), (SNat.p 1, 0, 12, 4), (SNat.p 1, 4, 0, 12), (SNat.p 1, 0, 4, 12)],
  [(SNat.p 1, 12, 2, 2), (SNat.p 1, 2, 12, 2), (SNat.p 1, 2, 2, 12)],
  [(SNat.p 1, 10, 6, 0), (SNat.p 1, 10, 0, 6), (SNat.p 1, 6, 10, 0), (SNat.p 1, 0, 10, 6), (SNat.p 1, 6, 0, 10), (SNat.p 1, 0, 6, 10)],
  [(SNat.p 1, 10, 4, 2), (SNat.p 1, 10, 2, 4), (SNat.p 1, 4, 10, 2), (SNat.p 1, 2, 10, 4), (SNat.p 1, 4, 2, 10), (SNat.p 1, 2, 4, 10)],
  [(SNat.p 1, 0, 8, 8), (SNat.p 1, 8, 0, 8), (SNat.p 1, 8, 8, 0)],
  [(SNat.p 1, 8, 6, 2), (SNat.p 1, 8, 2, 6), (SNat.p 1, 6, 8, 2), (SNat.p 1, 2, 8, 6), (SNat.p 1, 6, 2, 8), (SNat.p 1, 2, 6, 8)],
  [(SNat.p 1, 8, 4, 4), (SNat.p 1, 4, 8, 4), (SNat.p 1, 4, 4, 8)],
  [(SNat.p 1, 4, 6, 6), (SNat.p 1, 6, 4, 6), (SNat.p 1, 6, 6, 4)]
]

def B_A2g_0 : List (List BasisTerm) :=
[
  [(SNat.p 1, 4, 2, 0), (SNat.m 1, 4, 0, 2), (SNat.m 1, 2, 4, 0), (SNat.p 1, 0, 4, 2), (SNat.p 1, 2, 0, 4), (SNat.m 1, 0, 2, 4)],
  [(SNat.p 1, 6, 2, 0), (SNat.m 1, 6, 0, 2), (SNat.m 1, 2, 6, 0), (SNat.p 1, 0, 6, 2), (SNat.p 1, 2, 0, 6), (SNat.m 1, 0, 2, 6)],
  [(SNat.p 1, 8, 2, 0), (SNat.m 1, 8, 0, 2), (SNat.m 1, 2, 8, 0), (SNat.p 1, 0, 8, 2), (SNat.p 1, 2, 0, 8), (SNat.m 1, 0, 2, 8)],
  [(SNat.p 1, 6, 4, 0), (SNat.m 1, 6, 0, 4), (SNat.m 1, 4, 6, 0), (SNat.p 1, 0, 6, 4), (SNat.p 1, 4, 0, 6), (SNat.m 1, 0, 4, 6)],
  [(SNat.p 1, 10, 2, 0), (SNat.m 1, 10, 0, 2), (SNat.m 1, 2, 10, 0), (SNat.p 1, 0, 10, 2), (SNat.p 1, 2, 0, 10), (SNat.m 1, 0, 2, 10)],
  [(SNat.p 1, 8, 4, 0), (SNat.m 1, 8, 0, 4), (SNat.m 1, 4, 8, 0), (SNat.p 1, 0, 8, 4), (SNat.p 1, 4, 0, 8), (SNat.m 1, 0, 4, 8)],
  [(SNat.p 1, 6, 4, 2), (SNat.m 1, 6, 2, 4), (SNat.m 1, 4, 6, 2), (SNat.p 1, 2, 6, 4), (SNat.p 1, 4, 2, 6), (SNat.m 1, 2, 4, 6)],
  [(SNat.p 1, 12, 2, 0), (SNat.m 1, 12, 0, 2), (SNat.m 1, 2, 12, 0), (SNat.p 1, 0, 12, 2), (SNat.p 1, 2, 0, 12), (SNat.m 1, 0, 2, 12)],
  [(SNat.p 1, 10, 4, 0), (SNat.m 1, 10, 0, 4), (SNat.m 1, 4, 10, 0), (SNat.p 1, 0, 10, 4), (SNat.p 1, 4, 0, 10), (SNat.m 1, 0, 4, 10)],
  [(SNat.p 1, 8, 6, 0), (SNat.m 1, 8, 0, 6), (SNat.m 1, 6, 8, 0), (SNat.p 1, 0, 8, 6), (SNat.p 1, 6, 0, 8), (SNat.m 1, 0, 6, 8)],
  [(SNat.p 1, 8, 4, 2), (SNat.m 1, 8, 2, 4), (SNat.m 1, 4, 8, 2), (SNat.p 1, 2, 8, 4), (SNat.p 1, 4, 2, 8), (SNat.m 1, 2, 4, 8)],
  [(SNat.p 1, 14, 2, 0), (SNat.m 1, 14, 0, 2), (SNat.m 1, 2, 14, 0), (SNat.p 1, 0, 14, 2), (SNat.p 1, 2, 0, 14), (SNat.m 1, 0, 2, 14)],
  [(SNat.p 1, 12, 4, 0), (SNat.m 1, 12, 0, 4), (SNat.m 1, 4, 12, 0), (SNat.p 1, 0, 12, 4), (SNat.p 1, 4, 0, 12), (SNat.m 1, 0, 4, 12)],
  [(SNat.p 1, 10, 6, 0), (SNat.m 1, 10, 0, 6), (SNat.m 1, 6, 10, 0), (SNat.p 1, 0, 10, 6), (SNat.p 1, 6, 0, 10), (SNat.m 1, 0, 6, 10)],
  [(SNat.p 1, 10, 4, 2), (SNat.m 1, 10, 2, 4), (SNat.m 1, 4, 10, 2), (SNat.p 1, 2, 10, 4), (SNat.p 1, 4, 2, 10), (SNat.m 1, 2, 4, 10)],
  [(SNat.p 1, 8, 6, 2), (SNat.m 1, 8, 2, 6), (SNat.m 1, 6, 8, 2), (SNat.p 1, 2, 8, 6), (SNat.p 1, 6, 2, 8), (SNat.m 1, 2, 6, 8)]
]

def B_Eg_0 : List (List BasisTerm) :=
[
  [(SNat.p 1, 2, 0, 0), (SNat.m 1, 0, 2, 0)],
  [(SNat.p 1, 4, 0, 0), (SNat.m 1, 0, 4, 0)],
  [(SNat.p 1, 0, 2, 2), (SNat.m 1, 2, 0, 2)],
  [(SNat.p 1, 6, 0, 0), (SNat.m 1, 0, 6, 0)],
  [(SNat.p 1, 4, 2, 0), (SNat.p 1, 4, 0, 2), (SNat.m 1, 2, 4, 0), (SNat.m 1, 0, 4, 2)],
  [(SNat.p 1, 4, 2, 0), (SNat.m 1, 4, 0, 2), (SNat.p 1, 0, 4, 2), (SNat.m 1, 2, 4, 0), (SNat.m 2, 2, 0, 4), (SNat.p 2, 0, 2, 4)],
  [(SNat.p 1, 8, 0, 0), (SNat.m 1, 0, 8, 0)],
  [(SNat.p 1, 6, 2, 0), (SNat.p 1, 6, 0, 2), (SNat.m 1, 2, 6, 0), (SNat.m 1, 0, 6, 2)],
  [(SNat.p 1, 6, 2, 0), (SNat.m 1, 6, 0, 2), (SNat.p 1, 0, 6, 2), (SNat.m 1, 2, 6, 0), (SNat.m 2, 2, 0, 6), (SNat.p 2, 0, 2, 6)],
  [(SNat.p 1, 0, 4, 4), (SNat.m 1, 4, 0, 4)],
  [(SNat.p 1, 4, 2, 2), (SNat.m 1, 2, 4, 2)],
  [(SNat.p 1, 10, 0, 0), (SNat.m 1, 0, 10, 0)],
  [(SNat.p 1, 8, 2, 0), (SNat.p 1, 8, 0, 2), (SNat.m 1, 2, 8, 0), (SNat.m 1, 0, 8, 2)],
  [(SNat.p 1, 8, 2, 0), (SNat.m 1, 8, 0, 2), (SNat.p 1, 0, 8, 2), (SNat.m 1, 2, 8, 0), (SNat.m 2, 2, 0, 8), (SNat.p 2, 0, 2, 8)],
  [(SNat.p 1, 6, 4, 0), (SNat.p 1, 6, 0, 4), (SNat.m 1, 4, 6, 0), (SNat.m 1, 0, 6, 4)],
  [(SNat.p 1, 6, 4, 0), (SNat.m 1, 6, 0, 4), (SNat.p 1, 0, 6, 4), (SNat.m 1, 4, 6, 0), (SNat.m 2, 4, 0, 6), (SNat.p 2, 0, 4, 6)],
  [(SNat.p 1, 6, 2, 2), (SNat.m 1, 2, 6, 2)],
  [(SNat.p 1, 2, 4, 4), (SNat.m 1, 4, 2, 4)],
  [(SNat.p 1, 12, 0, 0), (SNat.m 1, 0, 12, 0)],
  [(SNat.p 1, 10, 2, 0), (SNat.p 1, 10, 0, 2), (SNat.m 1, 2, 10, 0), (SNat.m 1, 0, 10, 2)],
  [(SNat.p 1, 10, 2, 0), (SNat.m 1, 10, 0, 2), (SNat.p 1, 0, 10, 2), (SNat.m 1, 2, 10, 0), (SNat.m 2, 2, 0, 10), (SNat.p 2, 0, 2, 10)],
  [(SNat.p 1, 8, 4, 0), (SNat.p 1, 8, 0, 4), (SNat.m 1, 4, 8, 0), (SNat.m 1, 0, 8, 4)],
  [(SNat.p 1, 8, 4, 0), (SNat.m 1, 8, 0, 4), (SNat.p 1, 0, 8, 4), (SNat.m 1, 4, 8, 0), (SNat.m 2, 4, 0, 8), (SNat.p 2, 0, 4, 8)],
  [(SNat.p 1, 8, 2, 2), (SNat.m 1, 2, 8, 2)],
  [(SNat.p 1, 0, 6, 6), (SNat.m 1, 6, 0, 6)],
  [(SNat.p 1, 6, 4, 2), (SNat.p 1, 6, 2, 4), (SNat.m 1, 4, 6, 2), (SNat.m 1, 2, 6, 4)],
  [(SNat.p 1, 6, 4, 2), (SNat.m 1, 6, 2, 4), (SNat.p 1, 2, 6, 4), (SNat.m 1, 4, 6, 2), (SNat.m 2, 4, 2, 6), (SNat.p 2, 2, 4, 6)],
  [(SNat.p 1, 14, 0, 0), (SNat.m 1, 0, 14, 0)],
  [(SNat.p 1, 12, 2, 0), (SNat.p 1, 12, 0, 2), (SNat.m 1, 2, 12, 0), (SNat.m 1, 0, 12, 2)],
  [(SNat.p 1, 12, 2, 0), (SNat.m 1, 12, 0, 2), (SNat.p 1, 0, 12, 2), (SNat.m 1, 2, 12, 0), (SNat.m 2, 2, 0, 12), (SNat.p 2, 0, 2, 12)],
  [(SNat.p 1, 10, 4, 0), (SNat.p 1, 10, 0, 4), (SNat.m 1, 4, 10, 0), (SNat.m 1, 0, 10, 4)],
  [(SNat.p 1, 10, 4, 0), (SNat.m 1, 10, 0, 4), (SNat.p 1, 0, 10, 4), (SNat.m 1, 4, 10, 0), (SNat.m 2, 4, 0, 10), (SNat.p 2, 0, 4, 10)],
  [(SNat.p 1, 10, 2, 2), (SNat.m 1, 2, 10, 2)],
  [(SNat.p 1, 8, 6, 0), (SNat.p 1, 8, 0, 6), (SNat.m 1, 6, 8, 0), (SNat.m 1, 0, 8, 6)],
  [(SNat.p 1, 8, 6, 0), (SNat.m 1, 8, 0, 6), (SNat.p 1, 0, 8, 6), (SNat.m 1, 6, 8, 0), (SNat.m 2, 6, 0, 8), (SNat.p 2, 0, 6, 8)],
  [(SNat.p 1, 8, 4, 2), (SNat.p 1, 8, 2, 4), (SNat.m 1, 4, 8, 2), (SNat.m 1, 2, 8, 4)],
  [(SNat.p 1, 8, 4, 2), (SNat.m 1, 8, 2, 4), (SNat.p 1, 2, 8, 4), (SNat.m 1, 4, 8, 2), (SNat.m 2, 4, 2, 8), (SNat.p 2, 2, 4, 8)],
  [(SNat.p 1, 2, 6, 6), (SNat.m 1, 6, 2, 6)],
  [(SNat.p 1, 6, 4, 4), (SNat.m 1, 4, 6, 4)],
  [(SNat.p 1, 16, 0, 0), (SNat.m 1, 0, 16, 0)],
  [(SNat.p 1, 14, 2, 0), (SNat.p 1, 14, 0, 2), (SNat.m 1, 2, 14, 0), (SNat.m 1, 0, 14, 2)],
  [(SNat.p 1, 14, 2, 0), (SNat.m 1, 14, 0, 2), (SNat.p 1, 0, 14, 2), (SNat.m 1, 2, 14, 0), (SNat.m 2, 2, 0, 14), (SNat.p 2, 0, 2, 14)],
  [(SNat.p 1, 12, 4, 0), (SNat.p 1, 12, 0, 4), (SNat.m 1, 4, 12, 0), (SNat.m 1, 0, 12, 4)],
  [(SNat.p 1, 12, 4, 0), (SNat.m 1, 12, 0, 4), (SNat.p 1, 0, 12, 4), (SNat.m 1, 4, 12, 0), (SNat.m 2, 4, 0, 12), (SNat.p 2, 0, 4, 12)],
  [(SNat.p 1, 12, 2, 2), (SNat.m 1, 2, 12, 2)],
  [(SNat.p 1, 10, 6, 0), (SNat.p 1, 10, 0, 6), (SNat.m 1, 6, 10, 0), (SNat.m 1, 0, 10, 6)],
  [(SNat.p 1, 10, 6, 0), (SNat.m 1, 10, 0, 6), (SNat.p 1, 0, 10, 6), (SNat.m 1, 6, 10, 0), (SNat.m 2, 6, 0, 10), (SNat.p 2, 0, 6, 10)],
  [(SNat.p 1, 10, 4, 2), (SNat.p 1, 10, 2, 4), (SNat.m 1, 4, 10, 2), (SNat.m 1, 2, 10, 4)],
  [(SNat.p 1, 10, 4, 2), (SNat.m 1, 10, 2, 4), (SNat.p 1, 2, 10, 4), (SNat.m 1, 4, 10, 2), (SNat.m 2, 4, 2, 10), (SNat.p 2, 2, 4, 10)],
  [(SNat.p 1, 0, 8, 8), (SNat.m 1, 8, 0, 8)],
  [(SNat.p 1, 8, 6, 2), (SNat.p 1, 8, 2, 6), (SNat.m 1, 6, 8, 2), (SNat.m 1, 2, 8, 6)],
  [(SNat.p 1, 8, 6, 2), (SNat.m 1, 8, 2, 6), (SNat.p 1, 2, 8, 6), (SNat.m 1, 6, 8, 2), (SNat.m 2, 6, 2, 8), (SNat.p 2, 2, 6, 8)],
  [(SNat.p 1, 8, 4, 4), (SNat.m 1, 4, 8, 4)],
  [(SNat.p 1, 4, 6, 6), (SNat.m 1, 6, 4, 6)]
]

def B_Eg_1 : List (List BasisTerm) :=
[
  [(SNat.p 1, 2, 0, 0), (SNat.p 1, 0, 2, 0), (SNat.m 2, 0, 0, 2)],
  [(SNat.p 1, 4, 0, 0), (SNat.p 1, 0, 4, 0), (SNat.m 2, 0, 0, 4)],
  [(SNat.p 1, 0, 2, 2), (SNat.p 1, 2, 0, 2), (SNat.m 2, 2, 2, 0)],
  [(SNat.p 1, 6, 0, 0), (SNat.p 1, 0, 6, 0), (SNat.m 2, 0, 0, 6)],
  [(SNat.p 1, 4, 2, 0), (SNat.p 1, 4, 0, 2), (SNat.p 1, 2, 4, 0), (SNat.p 1, 0, 4, 2), (SNat.m 2, 2, 0, 4), (SNat.m 2, 0, 2, 4)],
  [(SNat.m 3, 4, 2, 0), (SNat.p 3, 4, 0, 2), (SNat.p 3, 0, 4, 2), (SNat.m 3, 2, 4, 0)],
  [(SNat.p 1, 8, 0, 0), (SNat.p 1, 0, 8, 0), (SNat.m 2, 0, 0, 8)],
  [(SNat.p 1, 6, 2, 0), (SNat.p 1, 6, 0, 2), (SNat.p 1, 2, 6, 0), (SNat.p 1, 0, 6, 2), (SNat.m 2, 2, 0, 6), (SNat.m 2, 0, 2, 6)],
  [(SNat.m 3, 6, 2, 0), (SNat.p 3, 6, 0, 2), (SNat.p 3, 0, 6, 2), (SNat.m 3, 2, 6, 0)],
  [(SNat.p 1, 0, 4, 4), (SNat.p 1, 4, 0, 4), (SNat.m 2, 4, 4, 0)],
  [(SNat.p 1, 4, 2, 2), (SNat.p 1, 2, 4, 2), (SNat.m 2, 2, 2, 4)],
  [(SNat.p 1, 10, 0, 0), (SNat.p 1, 0, 10, 0), (SNat.m 2, 0, 0, 10)],
  [(SNat.p 1, 8, 2, 0), (SNat.p 1, 8, 0, 2), (SNat.p 1, 2, 8, 0), (SNat.p 1, 0, 8, 2), (SNat.m 2, 2, 0, 8), (SNat.m 2, 0, 2, 8)],
  [(SNat.m 3, 8, 2, 0), (SNat.p 3, 8, 0, 2), (SNat.p 3, 0, 8, 2), (SNat.m 3, 2, 8, 0)],
  [(SNat.p 1, 6, 4, 0), (SNat.p 1, 6, 0, 4), (SNat.p 1, 4, 6, 0), (SNat.p 1, 0, 6, 4), (SNat.m 2, 4, 0, 6), (SNat.m 2, 0, 4, 6)],
  [(SNat.m 3, 6, 4, 0), (SNat.p 3, 6, 0, 4), (SNat.p 3, 0, 6, 4), (SNat.m 3, 4, 6, 0)],
  [(SNat.p 1, 6, 2, 2), (SNat.p 1, 2, 6, 2), (SNat.m 2, 2, 2, 6)],
  [(SNat.p 1, 2, 4, 4), (SNat.p 1, 4, 2, 4), (SNat.m 2, 4, 4, 2)],
  [(SNat.p 1, 12, 0, 0), (SNat.p 1, 0, 12, 0), (SNat.m 2, 0, 0, 12)],
  [(SNat.p 1, 10, 2, 0), (SNat.p 1, 10, 0, 2), (SNat.p 1, 2, 10, 0), (SNat.p 1, 0, 10, 2), (SNat.m 2, 2, 0, 10), (SNat.m 2, 0, 2, 10)],
  [(SNat.m 3, 10, 2, 0), (SNat.p 3, 10, 0, 2), (SNat.p 3, 0, 10, 2), (SNat.m 3, 2, 10, 0)],
  [(SNat.p 1, 8, 4, 0), (SNat.p 1, 8, 0, 4), (SNat.p 1, 4, 8, 0), (SNat.p 1, 0, 8, 4), (SNat.m 2, 4, 0, 8), (SNat.m 2, 0, 4, 8)],
  [(SNat.m 3, 8, 4, 0), (SNat.p 3, 8, 0, 4), (SNat.p 3, 0, 8, 4), (SNat.m 3, 4, 8, 0)],
  [(SNat.p 1, 8, 2, 2), (SNat.p 1, 2, 8, 2), (SNat.m 2, 2, 2, 8)],
  [(SNat.p 1, 0, 6, 6), (SNat.p 1, 6, 0, 6), (SNat.m 2, 6, 6, 0)],
  [(SNat.p 1, 6, 4, 2), (SNat.p 1, 6, 2, 4), (SNat.p 1, 4, 6, 2), (SNat.p 1, 2, 6, 4), (SNat.m 2, 4, 2, 6), (SNat.m 2, 2, 4, 6)],
  [(SNat.m 3, 6, 4, 2), (SNat.p 3, 6, 2, 4), (SNat.p 3, 2, 6, 4), (SNat.m 3, 4, 6, 2)],
  [(SNat.p 1, 14, 0, 0), (SNat.p 1, 0, 14, 0), (SNat.m 2, 0, 0, 14)],
  [(SNat.p 1, 12, 2, 0), (SNat.p 1, 12, 0, 2), (SNat.p 1, 2, 12, 0), (SNat.p 1, 0, 12, 2), (SNat.m 2, 2, 0, 12), (SNat.m 2, 0, 2, 12)],
  [(SNat.m 3, 12, 2, 0), (SNat.p 3, 12, 0, 2), (SNat.p 3, 0, 12, 2), (SNat.m 3, 2, 12, 0)],
  [(SNat.p 1, 10, 4, 0), (SNat.p 1, 10, 0, 4), (SNat.p 1, 4, 10, 0), (SNat.p 1, 0, 10, 4), (SNat.m 2, 4, 0, 10), (SNat.m 2, 0, 4, 10)],
  [(SNat.m 3, 10, 4, 0), (SNat.p 3, 10, 0, 4), (SNat.p 3, 0, 10, 4), (SNat.m 3, 4, 10, 0)],
  [(SNat.p 1, 10, 2, 2), (SNat.p 1, 2, 10, 2), (SNat.m 2, 2, 2, 10)],
  [(SNat.p 1, 8, 6, 0), (SNat.p 1, 8, 0, 6), (SNat.p 1, 6, 8, 0), (SNat.p 1, 0, 8, 6), (SNat.m 2, 6, 0, 8), (SNat.m 2, 0, 6, 8)],
  [(SNat.m 3, 8, 6, 0), (SNat.p 3, 8, 0, 6), (SNat.p 3, 0, 8, 6), (SNat.m 3, 6, 8, 0)],
  [(SNat.p 1, 8, 4, 2), (SNat.p 1, 8, 2, 4), (SNat.p 1, 4, 8, 2), (SNat.p 1, 2, 8, 4), (SNat.m 2, 4, 2, 8), (SNat.m 2, 2, 4, 8)],
  [(SNat.m 3, 8, 4, 2), (SNat.p 3, 8, 2, 4), (SNat.p 3, 2, 8, 4), (SNat.m 3, 4, 8, 2)],
  [(SNat.p 1, 2, 6, 6), (SNat.p 1, 6, 2, 6), (SNat.m 2, 6, 6, 2)],
  [(SNat.p 1, 6, 4, 4), (SNat.p 1, 4, 6, 4), (SNat.m 2, 4, 4, 6)],
  [(SNat.p 1, 16, 0, 0), (SNat.p 1, 0, 16, 0), (SNat.m 2, 0, 0, 16)],
  [(SNat.p 1, 14, 2, 0), (SNat.p 1, 14, 0, 2), (SNat.p 1, 2, 14, 0), (SNat.p 1, 0, 14, 2), (SNat.m 2, 2, 0, 14), (SNat.m 2, 0, 2, 14)],
  [(SNat.m 3, 14, 2, 0), (SNat.p 3, 14, 0, 2), (SNat.p 3, 0, 14, 2), (SNat.m 3, 2, 14, 0)],
  [(SNat.p 1, 12, 4, 0), (SNat.p 1, 12, 0, 4), (SNat.p 1, 4, 12, 0), (SNat.p 1, 0, 12, 4), (SNat.m 2, 4, 0, 12), (SNat.m 2, 0, 4, 12)],
  [(SNat.m 3, 12, 4, 0), (SNat.p 3, 12, 0, 4), (SNat.p 3, 0, 12, 4), (SNat.m 3, 4, 12, 0)],
  [(SNat.p 1, 12, 2, 2), (SNat.p 1, 2, 12, 2), (SNat.m 2, 2, 2, 12)],
  [(SNat.p 1, 10, 6, 0), (SNat.p 1, 10, 0, 6), (SNat.p 1, 6, 10, 0), (SNat.p 1, 0, 10, 6), (SNat.m 2, 6, 0, 10), (SNat.m 2, 0, 6, 10)],
  [(SNat.m 3, 10, 6, 0), (SNat.p 3, 10, 0, 6), (SNat.p 3, 0, 10, 6), (SNat.m 3, 6, 10, 0)],
  [(SNat.p 1, 10, 4, 2), (SNat.p 1, 10, 2, 4), (SNat.p 1, 4, 10, 2), (SNat.p 1, 2, 10, 4), (SNat.m 2, 4, 2, 10), (SNat.m 2, 2, 4, 10)],
  [(SNat.m 3, 10, 4, 2), (SNat.p 3, 10, 2, 4), (SNat.p 3, 2, 10, 4), (SNat.m 3, 4, 10, 2)],
  [(SNat.p 1, 0, 8, 8), (SNat.p 1, 8, 0, 8), (SNat.m 2, 8, 8, 0)],
  [(SNat.p 1, 8, 6, 2), (SNat.p 1, 8, 2, 6), (SNat.p 1, 6, 8, 2), (SNat.p 1, 2, 8, 6), (SNat.m 2, 6, 2, 8), (SNat.m 2, 2, 6, 8)],
  [(SNat.m 3, 8, 6, 2), (SNat.p 3, 8, 2, 6), (SNat.p 3, 2, 8, 6), (SNat.m 3, 6, 8, 2)],
  [(SNat.p 1, 8, 4, 4), (SNat.p 1, 4, 8, 4), (SNat.m 2, 4, 4, 8)],
  [(SNat.p 1, 4, 6, 6), (SNat.p 1, 6, 4, 6), (SNat.m 2, 6, 6, 4)]
]

def B_A2u_0 : List (List BasisTerm) :=
[
  [(SNat.p 1, 1, 1, 1)],
  [(SNat.p 1, 3, 1, 1), (SNat.p 1, 1, 3, 1), (SNat.p 1, 1, 1, 3)],
  [(SNat.p 1, 5, 1, 1), (SNat.p 1, 1, 5, 1), (SNat.p 1, 1, 1, 5)],
  [(SNat.p 1, 1, 3, 3), (SNat.p 1, 3, 1, 3), (SNat.p 1, 3, 3, 1)],
  [(SNat.p 1, 7, 1, 1), (SNat.p 1, 1, 7, 1), (SNat.p 1, 1, 1, 7)],
  [(SNat.p 1, 5, 3, 1), (SNat.p 1, 5, 1, 3), (SNat.p 1, 3, 5, 1), (SNat.p 1, 1, 5, 3), (SNat.p 1, 3, 1, 5), (SNat.p 1, 1, 3, 5)],
  [(SNat.p 1, 3, 3, 3)],
  [(SNat.p 1, 9, 1, 1), (SNat.p 1, 1, 9, 1), (SNat.p 1, 1, 1, 9)],
  [(SNat.p 1, 7, 3, 1), (SNat.p 1, 7, 1, 3), (SNat.p 1, 3, 7, 1), (SNat.p 1, 1, 7, 3), (SNat.p 1, 3, 1, 7), (SNat.p 1, 1, 3, 7)],
  [(SNat.p 1, 1, 5, 5), (SNat.p 1, 5, 1, 5), (SNat.p 1, 5, 5, 1)],
  [(SNat.p 1, 5, 3, 3), (SNat.p 1, 3, 5, 3), (SNat.p 1, 3, 3, 5)],
  [(SNat.p 1, 11, 1, 1), (SNat.p 1, 1, 11, 1), (SNat.p 1, 1, 1, 11)],
  [(SNat.p 1, 9, 3, 1), (SNat.p 1, 9, 1, 3), (SNat.p 1, 3, 9, 1), (SNat.p 1, 1, 9, 3), (SNat.p 1, 3, 1, 9), (SNat.p 1, 1, 3, 9)],
  [(SNat.p 1, 7, 5, 1), (SNat.p 1, 7, 1, 5), (SNat.p 1, 5, 7, 1), (SNat.p 1, 1, 7, 5), (SNat.p 1, 5, 1, 7), (SNat.p 1, 1, 5, 7)],
  [(SNat.p 1, 7, 3, 3), (SNat.p 1, 3, 7, 3), (SNat.p 1, 3, 3, 7)],
  [(SNat.p 1, 3, 5, 5), (SNat.p 1, 5, 3, 5), (SNat.p 1, 5, 5, 3)],
  [(SNat.p 1, 13, 1, 1), (SNat.p 1, 1, 13, 1), (SNat.p 1, 1, 1, 13)],
  [(SNat.p 1, 11, 3, 1), (SNat.p 1, 11, 1, 3), (SNat.p 1, 3, 11, 1), (SNat.p 1, 1, 11, 3), (SNat.p 1, 3, 1, 11), (SNat.p 1, 1, 3, 11)],
  [(SNat.p 1, 9, 5, 1), (SNat.p 1, 9, 1, 5), (SNat.p 1, 5, 9, 1), (SNat.p 1, 1, 9, 5), (SNat.p 1, 5, 1, 9), (SNat.p 1, 1, 5, 9)],
  [(SNat.p 1, 9, 3, 3), (SNat.p 1, 3, 9, 3), (SNat.p 1, 3, 3, 9)],
  [(SNat.p 1, 1, 7, 7), (SNat.p 1, 7, 1, 7), (SNat.p 1, 7, 7, 1)],
  [(SNat.p 1, 7, 5, 3), (SNat.p 1, 7, 3, 5), (SNat.p 1, 5, 7, 3), (SNat.p 1, 3, 7, 5), (SNat.p 1, 5, 3, 7), (SNat.p 1, 3, 5, 7)],
  [(SNat.p 1, 5, 5, 5)],
  [(SNat.p 1, 15, 1, 1), (SNat.p 1, 1, 15, 1), (SNat.p 1, 1, 1, 15)],
  [(SNat.p 1, 13, 3, 1), (SNat.p 1, 13, 1, 3), (SNat.p 1, 3, 13, 1), (SNat.p 1, 1, 13, 3), (SNat.p 1, 3, 1, 13), (SNat.p 1, 1, 3, 13)],
  [(SNat.p 1, 11, 5, 1), (SNat.p 1, 11, 1, 5), (SNat.p 1, 5, 11, 1), (SNat.p 1, 1, 11, 5), (SNat.p 1, 5, 1, 11), (SNat.p 1, 1, 5, 11)],
  [(SNat.p 1, 11, 3, 3), (SNat.p 1, 3, 11, 3), (SNat.p 1, 3, 3, 11)],
  [(SNat.p 1, 9, 7, 1), (SNat.p 1, 9, 1, 7), (SNat.p 1, 7, 9, 1), (SNat.p 1, 1, 9, 7), (SNat.p 1, 7, 1, 9), (SNat.p 1, 1, 7, 9)],
  [(SNat.p 1, 9, 5, 3), (SNat.p 1, 9, 3, 5), (SNat.p 1, 5, 9, 3), (SNat.p 1, 3, 9, 5), (SNat.p 1, 5, 3, 9), (SNat.p 1, 3, 5, 9)],
  [(SNat.p 1, 3, 7, 7), (SNat.p 1, 7, 3, 7), (SNat.p 1, 7, 7, 3)],
  [(SNat.p 1, 7, 5, 5), (SNat.p 1, 5, 7, 5), (SNat.p 1, 5, 5, 7)]
]

def B_A1u_0 : List (List BasisTerm) :=
[
  [(SNat.p 1, 5, 3, 1), (SNat.m 1, 5, 1, 3), (SNat.m 1, 3, 5, 1), (SNat.p 1, 1, 5, 3), (SNat.p 1, 3, 1, 5), (SNat.m 1, 1, 3, 5)],
  [(SNat.p 1, 7, 3, 1), (SNat.m 1, 7, 1, 3), (SNat.m 1, 3, 7, 1), (SNat.p 1, 1, 7, 3), (SNat.p 1, 3, 1, 7), (SNat.m 1, 1, 3, 7)],
  [(SNat.p 1, 9, 3, 1), (SNat.m 1, 9, 1, 3), (SNat.m 1, 3, 9, 1), (SNat.p 1, 1, 9, 3), (SNat.p 1, 3, 1, 9), (SNat.m 1, 1, 3, 9)],
  [(SNat.p 1, 7, 5, 1), (SNat.m 1, 7, 1, 5), (SNat.m 1, 5, 7, 1), (SNat.p 1, 1, 7, 5), (SNat.p 1, 5, 1, 7), (SNat.m 1, 1, 5, 7)],
  [(SNat.p 1, 11, 3, 1), (SNat.m 1, 11, 1, 3), (SNat.m 1, 3, 11, 1), (SNat.p 1, 1, 11, 3), (SNat.p 1, 3, 1, 11), (SNat.m 1, 1, 3, 11)],
  [(SNat.p 1, 9, 5, 1), (SNat.m 1, 9, 1, 5), (SNat.m 1, 5, 9, 1), (SNat.p 1, 1, 9, 5), (SNat.p 1, 5, 1, 9), (SNat.m 1, 1, 5, 9)],
  [(SNat.p 1, 7, 5, 3), (SNat.m 1, 7, 3, 5), (SNat.m 1, 5, 7, 3), (SNat.p 1, 3, 7, 5), (SNat.p 1, 5, 3, 7), (SNat.m 1, 3, 5, 7)],
  [(SNat.p 1, 13, 3, 1), (SNat.m 1, 13, 1, 3), (SNat.m 1, 3, 13, 1), (SNat.p 1, 1, 13, 3), (SNat.p 1, 3, 1, 13), (SNat.m 1, 1, 3, 13)],
  [(SNat.p 1, 11, 5, 1), (SNat.m 1, 11, 1, 5), (SNat.m 1, 5, 11, 1), (SNat.p 1, 1, 11, 5), (SNat.p 1, 5, 1, 11), (SNat.m 1, 1, 5, 11)],
  [(SNat.p 1, 9, 7, 1), (SNat.m 1, 9, 1, 7), (SNat.m 1, 7, 9, 1), (SNat.p 1, 1, 9, 7), (SNat.p 1, 7, 1, 9), (SNat.m 1, 1, 7, 9)],
  [(SNat.p 1, 9, 5, 3), (SNat.m 1, 9, 3, 5), (SNat.m 1, 5, 9, 3), (SNat.p 1, 3, 9, 5), (SNat.p 1, 5, 3, 9), (SNat.m 1, 3, 5, 9)]
]

def B_Eu_0 : List (List BasisTerm) :=
[
  [(SNat.p 1, 3, 1, 1), (SNat.m 1, 1, 3, 1)],
  [(SNat.p 1, 5, 1, 1), (SNat.m 1, 1, 5, 1)],
  [(SNat.p 1, 1, 3, 3), (SNat.m 1, 3, 1, 3)],
  [(SNat.p 1, 7, 1, 1), (SNat.m 1, 1, 7, 1)],
  [(SNat.p 1, 5, 3, 1), (SNat.p 1, 5, 1, 3), (SNat.m 1, 3, 5, 1), (SNat.m 1, 1, 5, 3)],
  [(SNat.p 1, 5, 3, 1), (SNat.m 1, 5, 1, 3), (SNat.p 1, 1, 5, 3), (SNat.m 1, 3, 5, 1), (SNat.m 2, 3, 1, 5), (SNat.p 2, 1, 3, 5)],
  [(SNat.p 1, 9, 1, 1), (SNat.m 1, 1, 9, 1)],
  [(SNat.p 1, 7, 3, 1), (SNat.p 1, 7, 1, 3), (SNat.m 1, 3, 7, 1), (SNat.m 1, 1, 7, 3)],
  [(SNat.p 1, 7, 3, 1), (SNat.m 1, 7, 1, 3), (SNat.p 1, 1, 7, 3), (SNat.m 1, 3, 7, 1), (SNat.m 2, 3, 1, 7), (SNat.p 2, 1, 3, 7)],
  [(SNat.p 1, 1, 5, 5), (SNat.m 1, 5, 1, 5)],
  [(SNat.p 1, 5, 3, 3), (SNat.m 1, 3, 5, 3)],
  [(SNat.p 1, 11, 1, 1), (SNat.m 1, 1, 11, 1)],
  [(SNat.p 1, 9, 3, 1), (SNat.p 1, 9, 1, 3), (SNat.m 1, 3, 9, 1), (SNat.m 1, 1, 9, 3)],
  [(SNat.p 1, 9, 3, 1), (SNat.m 1, 9, 1, 3), (SNat.p 1, 1, 9, 3), (SNat.m 1, 3, 9, 1), (SNat.m 2, 3, 1, 9), (SNat.p 2, 1, 3, 9)],
  [(SNat.p 1, 7, 5, 1), (SNat.p 1, 7, 1, 5), (SNat.m 1, 5, 7, 1), (SNat.m 1, 1, 7, 5)],
  [(SNat.p 1, 7, 5, 1), (SNat.m 1, 7, 1, 5), (SNat.p 1, 1, 7, 5), (SNat.m 1, 5, 7, 1), (SNat.m 2, 5, 1, 7), (SNat.p 2, 1, 5, 7)],
  [(SNat.p 1, 7, 3, 3), (SNat.m 1, 3, 7, 3)],
  [(SNat.p 1, 3, 5, 5), (SNat.m 1, 5, 3, 5)],
  [(SNat.p 1, 13, 1, 1), (SNat.m 1, 1, 13, 1)],
  [(SNat.p 1, 11, 3, 1), (SNat.p 1, 11, 1, 3), (SNat.m 1, 3, 11, 1), (SNat.m 1, 1, 11, 3)],
  [(SNat.p 1, 11, 3, 1), (SNat.m 1, 11, 1, 3), (SNat.p 1, 1, 11, 3), (SNat.m 1, 3, 11, 1), (SNat.m 2, 3, 1, 11), (SNat.p 2, 1, 3, 11)],
  [(SNat.p 1, 9, 5, 1), (SNat.p 1, 9, 1, 5), (SNat.m 1, 5, 9, 1), (SNat.m 1, 1, 9, 5)],
  [(SNat.p 1, 9, 5, 1), (SNat.m 1, 9, 1, 5), (SNat.p 1, 1, 9, 5), (SNat.m 1, 5, 9, 1), (SNat.m 2, 5, 1, 9), (SNat.p 2, 1, 5, 9)],
  [(SNat.p 1, 9, 3, 3), (SNat.m 1, 3, 9, 3)],
  [(SNat.p 1, 1, 7, 7), (SNat.m 1, 7, 1, 7)],
  [(SNat.p 1, 7, 5, 3), (SNat.p 1, 7, 3, 5), (SNat.m 1, 5, 7, 3), (SNat.m 1, 3, 7, 5)],
  [(SNat.p 1, 7, 5, 3), (SNat.m 1, 7, 3, 5), (SNat.p 1, 3, 7, 5), (SNat.m 1, 5, 7, 3), (SNat.m 2, 5, 3, 7), (SNat.p 2, 3, 5, 7)],
  [(SNat.p 1, 15, 1, 1), (SNat.m 1, 1, 15, 1)],
  [(SNat.p 1, 13, 3, 1), (SNat.p 1, 13, 1, 3), (SNat.m 1, 3, 13, 1), (SNat.m 1, 1, 13, 3)],
  [(SNat.p 1, 13, 3, 1), (SNat.m 1, 13, 1, 3), (SNat.p 1, 1, 13, 3), (SNat.m 1, 3, 13, 1), (SNat.m 2, 3, 1, 13), (SNat.p 2, 1, 3, 13)],
  [(SNat.p 1, 11, 5, 1), (SNat.p 1, 11, 1, 5), (SNat.m 1, 5, 11, 1), (SNat.m 1, 1, 11, 5)],
  [(SNat.p 1, 11, 5, 1), (SNat.m 1, 11, 1, 5), (SNat.p 1, 1, 11, 5), (SNat.m 1, 5, 11, 1), (SNat.m 2, 5, 1, 11), (SNat.p 2, 1, 5, 11)],
  [(SNat.p 1, 11, 3, 3), (SNat.m 1, 3, 11, 3)],
  [(SNat.p 1, 9, 7, 1), (SNat.p 1, 9, 1, 7), (SNat.m 1, 7, 9, 1), (SNat.m 1, 1, 9, 7)],
  [(SNat.p 1, 9, 7, 1), (SNat.m 1, 9, 1, 7), (SNat.p 1, 1, 9, 7), (SNat.m 1, 7, 9, 1), (SNat.m 2, 7, 1, 9), (SNat.p 2, 1, 7, 9)],
  [(SNat.p 1, 9, 5, 3), (SNat.p 1, 9, 3, 5), (SNat.m 1, 5, 9, 3), (SNat.m 1, 3, 9, 5)],
  [(SNat.p 1, 9, 5, 3), (SNat.m 1, 9, 3, 5), (SNat.p 1, 3, 9, 5), (SNat.m 1, 5, 9, 3), (SNat.m 2, 5, 3, 9), (SNat.p 2, 3, 5, 9)],
  [(SNat.p 1, 3, 7, 7), (SNat.m 1, 7, 3, 7)],
  [(SNat.p 1, 7, 5, 5), (SNat.m 1, 5, 7, 5)]
]

def B_Eu_1 : List (List BasisTerm) :=
[
  [(SNat.p 1, 3, 1, 1), (SNat.p 1, 1, 3, 1), (SNat.m 2, 1, 1, 3)],
  [(SNat.p 1, 5, 1, 1), (SNat.p 1, 1, 5, 1), (SNat.m 2, 1, 1, 5)],
  [(SNat.p 1, 1, 3, 3), (SNat.p 1, 3, 1, 3), (SNat.m 2, 3, 3, 1)],
  [(SNat.p 1, 7, 1, 1), (SNat.p 1, 1, 7, 1), (SNat.m 2, 1, 1, 7)],
  [(SNat.p 1, 5, 3, 1), (SNat.p 1, 5, 1, 3), (SNat.p 1, 3, 5, 1), (SNat.p 1, 1, 5, 3), (SNat.m 2, 3, 1, 5), (SNat.m 2, 1, 3, 5)],
  [(SNat.m 3, 5, 3, 1), (SNat.p 3, 5, 1, 3), (SNat.p 3, 1, 5, 3), (SNat.m 3, 3, 5, 1)],
  [(SNat.p 1, 9, 1, 1), (SNat.p 1, 1, 9, 1), (SNat.m 2, 1, 1, 9)],
  [(SNat.p 1, 7, 3, 1), (SNat.p 1, 7, 1, 3), (SNat.p 1, 3, 7, 1), (SNat.p 1, 1, 7, 3), (SNat.m 2, 3, 1, 7), (SNat.m 2, 1, 3, 7)],
  [(SNat.m 3, 7, 3, 1), (SNat.p 3, 7, 1, 3), (SNat.p 3, 1, 7, 3), (SNat.m 3, 3, 7, 1)],
  [(SNat.p 1, 1, 5, 5), (SNat.p 1, 5, 1, 5), (SNat.m 2, 5, 5, 1)],
  [(SNat.p 1, 5, 3, 3), (SNat.p 1, 3, 5, 3), (SNat.m 2, 3, 3, 5)],
  [(SNat.p 1, 11, 1, 1), (SNat.p 1, 1, 11, 1), (SNat.m 2, 1, 1, 11)],
  [(SNat.p 1, 9, 3, 1), (SNat.p 1, 9, 1, 3), (SNat.p 1, 3, 9, 1), (SNat.p 1, 1, 9, 3), (SNat.m 2, 3, 1, 9), (SNat.m 2, 1, 3, 9)],
  [(SNat.m 3, 9, 3, 1), (SNat.p 3, 9, 1, 3), (SNat.p 3, 1, 9, 3), (SNat.m 3, 3, 9, 1)],
  [(SNat.p 1, 7, 5, 1), (SNat.p 1, 7, 1, 5), (SNat.p 1, 5, 7, 1), (SNat.p 1, 1, 7, 5), (SNat.m 2, 5, 1, 7), (SNat.m 2, 1, 5, 7)],
  [(SNat.m 3, 7, 5, 1), (SNat.p 3, 7, 1, 5), (SNat.p 3, 1, 7, 5), (SNat.m 3, 5, 7, 1)],
  [(SNat.p 1, 7, 3, 3), (SNat.p 1, 3, 7, 3), (SNat.m 2, 3, 3, 7)],
  [(SNat.p 1, 3, 5, 5), (SNat.p 1, 5, 3, 5), (SNat.m 2, 5, 5, 3)],
  [(SNat.p 1, 13, 1, 1), (SNat.p 1, 1, 13, 1), (SNat.m 2, 1, 1, 13)],
  [(SNat.p 1, 11, 3, 1), (SNat.p 1, 11, 1, 3), (SNat.p 1, 3, 11, 1), (SNat.p 1, 1, 11, 3), (SNat.m 2, 3, 1, 11), (SNat.m 2, 1, 3, 11)],
  [(SNat.m 3, 11, 3, 1), (SNat.p 3, 11, 1, 3), (SNat.p 3, 1, 11, 3), (SNat.m 3, 3, 11, 1)],
  [(SNat.p 1, 9, 5, 1), (SNat.p 1, 9, 1, 5), (SNat.p 1, 5, 9, 1), (SNat.p 1, 1, 9, 5), (SNat.m 2, 5, 1, 9), (SNat.m 2, 1, 5, 9)],
  [(SNat.m 3, 9, 5, 1), (SNat.p 3, 9, 1, 5), (SNat.p 3, 1, 9, 5), (SNat.m 3, 5, 9, 1)],
  [(SNat.p 1, 9, 3, 3), (SNat.p 1, 3, 9, 3), (SNat.m 2, 3, 3, 9)],
  [(SNat.p 1, 1, 7, 7), (SNat.p 1, 7, 1, 7), (SNat.m 2, 7, 7, 1)],
  [(SNat.p 1, 7, 5, 3), (SNat.p 1, 7, 3, 5), (SNat.p 1, 5, 7, 3), (SNat.p 1, 3, 7, 5), (SNat.m 2, 5, 3, 7), (SNat.m 2, 3, 5, 7)],
  [(SNat.m 3, 7, 5, 3), (SNat.p 3, 7, 3, 5), (SNat.p 3, 3, 7, 5), (SNat.m 3, 5, 7, 3)],
  [(SNat.p 1, 15, 1, 1), (SNat.p 1, 1, 15, 1), (SNat.m 2, 1, 1, 15)],
  [(SNat.p 1, 13, 3, 1), (SNat.p 1, 13, 1, 3), (SNat.p 1, 3, 13, 1), (SNat.p 1, 1, 13, 3), (SNat.m 2, 3, 1, 13), (SNat.m 2, 1, 3, 13)],
  [(SNat.m 3, 13, 3, 1), (SNat.p 3, 13, 1, 3), (SNat.p 3, 1, 13, 3), (SNat.m 3, 3, 13, 1)],
  [(SNat.p 1, 11, 5, 1), (SNat.p 1, 11, 1, 5), (SNat.p 1, 5, 11, 1), (SNat.p 1, 1, 11, 5), (SNat.m 2, 5, 1, 11), (SNat.m 2, 1, 5, 11)],
  [(SNat.m 3, 11, 5, 1), (SNat.p 3, 11, 1, 5), (SNat.p 3, 1, 11, 5), (SNat.m 3, 5, 11, 1)],
  [(SNat.p 1, 11, 3, 3), (SNat.p 1, 3, 11, 3), (SNat.m 2, 3, 3, 11)],
  [(SNat.p 1, 9, 7, 1), (SNat.p 1, 9, 1, 7), (SNat.p 1, 7, 9, 1), (SNat.p 1, 1, 9, 7), (SNat.m 2, 7, 1, 9), (SNat.m 2, 1, 7, 9)],
  [(SNat.m 3, 9, 7, 1), (SNat.p 3, 9, 1, 7), (SNat.p 3, 1, 9, 7), (SNat.m 3, 7, 9, 1)],
  [(SNat.p 1, 9, 5, 3), (SNat.p 1, 9, 3, 5), (SNat.p 1, 5, 9, 3), (SNat.p 1, 3, 9, 5), (SNat.m 2, 5, 3, 9), (SNat.m 2, 3, 5, 9)],
  [(SNat.m 3, 9, 5, 3), (SNat.p 3, 9, 3, 5), (SNat.p 3, 3, 9, 5), (SNat.m 3, 5, 9, 3)],
  [(SNat.p 1, 3, 7, 7), (SNat.p 1, 7, 3, 7), (SNat.m 2, 7, 7, 3)],
  [(SNat.p 1, 7, 5, 5), (SNat.p 1, 5, 7, 5), (SNat.m 2, 5, 5, 7)]
]

def B_T1u_0 : List (List BasisTerm) :=
[
  [(SNat.p 1, 1, 0, 0)],
  [(SNat.p 1, 1, 2, 0), (SNat.p 1, 1, 0, 2)],
  [(SNat.p 1, 3, 0, 0)],
  [(SNat.p 1, 1, 4, 0), (SNat.p 1, 1, 0, 4)],
  [(SNat.p 1, 1, 2, 2)],
  [(SNat.p 1, 3, 2, 0), (SNat.p 1, 3, 0, 2)],
  [(SNat.p 1, 5, 0, 0)],
  [(SNat.p 1, 1, 6, 0), (SNat.p 1, 1, 0, 6)],
  [(SNat.p 1, 1, 4, 2), (SNat.p 1, 1, 2, 4)],
  [(SNat.p 1, 3, 4, 0), (SNat.p 1, 3, 0, 4)],
  [(SNat.p 1, 3, 2, 2)],
  [(SNat.p 1, 5, 2, 0), (SNat.p 1, 5, 0, 2)],
  [(SNat.p 1, 7, 0, 0)],
  [(SNat.p 1, 1, 8, 0), (SNat.p 1, 1, 0, 8)],
  [(SNat.p 1, 1, 6, 2), (SNat.p 1, 1, 2, 6)],
  [(SNat.p 1, 1, 4, 4)],
  [(SNat.p 1, 3, 6, 0), (SNat.p 1, 3, 0, 6)],
  [(SNat.p 1, 3, 4, 2), (SNat.p 1, 3, 2, 4)],
  [(SNat.p 1, 5, 4, 0), (SNat.p 1, 5, 0, 4)],
  [(SNat.p 1, 5, 2, 2)],
  [(SNat.p 1, 7, 2, 0), (SNat.p 1, 7, 0, 2)],
  [(SNat.p 1, 9, 0, 0)],
  [(SNat.p 1, 1, 10, 0), (SNat.p 1, 1, 0, 10)],
  [(SNat.p 1, 1, 8, 2), (SNat.p 1, 1, 2, 8)],
  [(SNat.p 1, 1, 6, 4), (SNat.p 1, 1, 4, 6)],
  [(SNat.p 1, 3, 8, 0), (SNat.p 1, 3, 0, 8)],
  [(SNat.p 1, 3, 6, 2), (SNat.p 1, 3, 2, 6)],
  [(SNat.p 1, 3, 4, 4)],
  [(SNat.p 1, 5, 6, 0), (SNat.p 1, 5, 0, 6)],
  [(SNat.p 1, 5, 4, 2), (SNat.p 1, 5, 2, 4)],
  [(SNat.p 1, 7, 4, 0), (SNat.p 1, 7, 0, 4)],
  [(SNat.p 1, 7, 2, 2)],
  [(SNat.p 1, 9, 2, 0), (SNat.p 1, 9, 0, 2)],
  [(SNat.p 1, 11, 0, 0)],
  [(SNat.p 1, 1, 12, 0), (SNat.p 1, 1, 0, 12)],
  [(SNat.p 1, 1, 10, 2), (SNat.p 1, 1, 2, 10)],
  [(SNat.p 1, 1, 8, 4), (SNat.p 1, 1, 4, 8)],
  [(SNat.p 1, 1, 6, 6)],
  [(SNat.p 1, 3, 10, 0), (SNat.p 1, 3, 0, 10)],
  [(SNat.p 1, 3, 8, 2), (SNat.p 1, 3, 2, 8)],
  [(SNat.p 1, 3, 6, 4), (SNat.p 1, 3, 4, 6)],
  [(SNat.p 1, 5, 8, 0), (SNat.p 1, 5, 0, 8)],
  [(SNat.p 1, 5, 6, 2), (SNat.p 1, 5, 2, 6)],
  [(SNat.p 1, 5, 4, 4)],
  [(SNat.p 1, 7, 6, 0), (SNat.p 1, 7, 0, 6)],
  [(SNat.p 1, 7, 4, 2), (SNat.p 1, 7, 2, 4)],
  [(SNat.p 1, 9, 4, 0), (SNat.p 1, 9, 0, 4)],
  [(SNat.p 1, 9, 2, 2)],
  [(SNat.p 1, 11, 2, 0), (SNat.p 1, 11, 0, 2)],
  [(SNat.p 1, 13, 0, 0)],
  [(SNat.p 1, 1, 14, 0), (SNat.p 1, 1, 0, 14)],
  [(SNat.p 1, 1, 12, 2), (SNat.p 1, 1, 2, 12)],
  [(SNat.p 1, 1, 10, 4), (SNat.p 1, 1, 4, 10)],
  [(SNat.p 1, 1, 8, 6), (SNat.p 1, 1, 6, 8)],
  [(SNat.p 1, 3, 12, 0), (SNat.p 1, 3, 0, 12)],
  [(SNat.p 1, 3, 10, 2), (SNat.p 1, 3, 2, 10)],
  [(SNat.p 1, 3, 8, 4), (SNat.p 1, 3, 4, 8)],
  [(SNat.p 1, 3, 6, 6)],
  [(SNat.p 1, 5, 10, 0), (SNat.p 1, 5, 0, 10)],
  [(SNat.p 1, 5, 8, 2), (SNat.p 1, 5, 2, 8)],
  [(SNat.p 1, 5, 6, 4), (SNat.p 1, 5, 4, 6)],
  [(SNat.p 1, 7, 8, 0), (SNat.p 1, 7, 0, 8)],
  [(SNat.p 1, 7, 6, 2), (SNat.p 1, 7, 2, 6)],
  [(SNat.p 1, 7, 4, 4)],
  [(SNat.p 1, 9, 6, 0), (SNat.p 1, 9, 0, 6)],
  [(SNat.p 1, 9, 4, 2), (SNat.p 1, 9, 2, 4)],
  [(SNat.p 1, 11, 4, 0), (SNat.p 1, 11, 0, 4)],
  [(SNat.p 1, 11, 2, 2)],
  [(SNat.p 1, 13, 2, 0), (SNat.p 1, 13, 0, 2)],
  [(SNat.p 1, 15, 0, 0)],
  [(SNat.p 1, 1, 16, 0), (SNat.p 1, 1, 0, 16)],
  [(SNat.p 1, 1, 14, 2), (SNat.p 1, 1, 2, 14)],
  [(SNat.p 1, 1, 12, 4), (SNat.p 1, 1, 4, 12)],
  [(SNat.p 1, 1, 10, 6), (SNat.p 1, 1, 6, 10)],
  [(SNat.p 1, 1, 8, 8)],
  [(SNat.p 1, 3, 14, 0), (SNat.p 1, 3, 0, 14)],
  [(SNat.p 1, 3, 12, 2), (SNat.p 1, 3, 2, 12)],
  [(SNat.p 1, 3, 10, 4), (SNat.p 1, 3, 4, 10)],
  [(SNat.p 1, 3, 8, 6), (SNat.p 1, 3, 6, 8)],
  [(SNat.p 1, 5, 12, 0), (SNat.p 1, 5, 0, 12)],
  [(SNat.p 1, 5, 10, 2), (SNat.p 1, 5, 2, 10)],
  [(SNat.p 1, 5, 8, 4), (SNat.p 1, 5, 4, 8)],
  [(SNat.p 1, 5, 6, 6)],
  [(SNat.p 1, 7, 10, 0), (SNat.p 1, 7, 0, 10)],
  [(SNat.p 1, 7, 8, 2), (SNat.p 1, 7, 2, 8)],
  [(SNat.p 1, 7, 6, 4), (SNat.p 1, 7, 4, 6)],
  [(SNat.p 1, 9, 8, 0), (SNat.p 1, 9, 0, 8)],
  [(SNat.p 1, 9, 6, 2), (SNat.p 1, 9, 2, 6)],
  [(SNat.p 1, 9, 4, 4)],
  [(SNat.p 1, 11, 6, 0), (SNat.p 1, 11, 0, 6)],
  [(SNat.p 1, 11, 4, 2), (SNat.p 1, 11, 2, 4)],
  [(SNat.p 1, 13, 4, 0), (SNat.p 1, 13, 0, 4)],
  [(SNat.p 1, 13, 2, 2)],
  [(SNat.p 1, 15, 2, 0), (SNat.p 1, 15, 0, 2)],
  [(SNat.p 1, 17, 0, 0)]
]

def B_T1u_1 : List (List BasisTerm) :=
[
  [(SNat.p 1, 0, 1, 0)],
  [(SNat.p 1, 0, 1, 2), (SNat.p 1, 2, 1, 0)],
  [(SNat.p 1, 0, 3, 0)],
  [(SNat.p 1, 0, 1, 4), (SNat.p 1, 4, 1, 0)],
  [(SNat.p 1, 2, 1, 2)],
  [(SNat.p 1, 0, 3, 2), (SNat.p 1, 2, 3, 0)],
  [(SNat.p 1, 0, 5, 0)],
  [(SNat.p 1, 0, 1, 6), (SNat.p 1, 6, 1, 0)],
  [(SNat.p 1, 2, 1, 4), (SNat.p 1, 4, 1, 2)],
  [(SNat.p 1, 0, 3, 4), (SNat.p 1, 4, 3, 0)],
  [(SNat.p 1, 2, 3, 2)],
  [(SNat.p 1, 0, 5, 2), (SNat.p 1, 2, 5, 0)],
  [(SNat.p 1, 0, 7, 0)],
  [(SNat.p 1, 0, 1, 8), (SNat.p 1, 8, 1, 0)],
  [(SNat.p 1, 2, 1, 6), (SNat.p 1, 6, 1, 2)],
  [(SNat.p 1, 4, 1, 4)],
  [(SNat.p 1, 0, 3, 6), (SNat.p 1, 6, 3, 0)],
  [(SNat.p 1, 2, 3, 4), (SNat.p 1, 4, 3, 2)],
  [(SNat.p 1, 0, 5, 4), (SNat.p 1, 4, 5, 0)],
  [(SNat.p 1, 2, 5, 2)],
  [(SNat.p 1, 0, 7, 2), (SNat.p 1, 2, 7, 0)],
  [(SNat.p 1, 0, 9, 0)],
  [(SNat.p 1, 0, 1, 10), (SNat.p 1, 10, 1, 0)],
  [(SNat.p 1, 2, 1, 8), (SNat.p 1, 8, 1, 2)],
  [(SNat.p 1, 4, 1, 6), (SNat.p 1, 6, 1, 4)],
  [(SNat.p 1, 0, 3, 8), (SNat.p 1, 8, 3, 0)],
  [(SNat.p 1, 2, 3, 6), (SNat.p 1, 6, 3, 2)],
  [(SNat.p 1, 4, 3, 4)],
  [(SNat.p 1, 0, 5, 6), (SNat.p 1, 6, 5, 0)],
  [(SNat.p 1, 2, 5, 4), (SNat.p 1, 4, 5, 2)],
  [(SNat.p 1, 0, 7, 4), (SNat.p 1, 4, 7, 0)],
  [(SNat.p 1, 2, 7, 2)],
  [(SNat.p 1, 0, 9, 2), (SNat.p 1, 2, 9, 0)],
  [(SNat.p 1, 0, 11, 0)],
  [(SNat.p 1, 0, 1, 12), (SNat.p 1, 12, 1, 0)],
  [(SNat.p 1, 2, 1, 10), (SNat.p 1, 10, 1, 2)],
  [(SNat.p 1, 4, 1, 8), (SNat.p 1, 8, 1, 4)],
  [(SNat.p 1, 6, 1, 6)],
  [(SNat.p 1, 0, 3, 10), (SNat.p 1, 10, 3, 0)],
  [(SNat.p 1, 2, 3, 8), (SNat.p 1, 8, 3, 2)],
  [(SNat.p 1, 4, 3, 6), (SNat.p 1, 6, 3, 4)],
  [(SNat.p 1, 0, 5, 8), (SNat.p 1, 8, 5, 0)],
  [(SNat.p 1, 2, 5, 6), (SNat.p 1, 6, 5, 2)],
  [(SNat.p 1, 4, 5, 4)],
  [(SNat.p 1, 0, 7, 6), (SNat.p 1, 6, 7, 0)],
  [(SNat.p 1, 2, 7, 4), (SNat.p 1, 4, 7, 2)],
  [(SNat.p 1, 0, 9, 4), (SNat.p 1, 4, 9, 0)],
  [(SNat.p 1, 2, 9, 2)],
  [(SNat.p 1, 0, 11, 2), (SNat.p 1, 2, 11, 0)],
  [(SNat.p 1, 0, 13, 0)],
  [(SNat.p 1, 0, 1, 14), (SNat.p 1, 14, 1, 0)],
  [(SNat.p 1, 2, 1, 12), (SNat.p 1, 12, 1, 2)],
  [(SNat.p 1, 4, 1, 10), (SNat.p 1, 10, 1, 4)],
  [(SNat.p 1, 6, 1, 8), (SNat.p 1, 8, 1, 6)],
  [(SNat.p 1, 0, 3, 12), (SNat.p 1, 12, 3, 0)],
  [(SNat.p 1, 2, 3, 10), (SNat.p 1, 10, 3, 2)],
  [(SNat.p 1, 4, 3, 8), (SNat.p 1, 8, 3, 4)],
  [(SNat.p 1, 6, 3, 6)],
  [(SNat.p 1, 0, 5, 10), (SNat.p 1, 10, 5, 0)],
  [(SNat.p 1, 2, 5, 8), (SNat.p 1, 8, 5, 2)],
  [(SNat.p 1, 4, 5, 6), (SNat.p 1, 6, 5, 4)],
  [(SNat.p 1, 0, 7, 8), (SNat.p 1, 8, 7, 0)],
  [(SNat.p 1, 2, 7, 6), (SNat.p 1, 6, 7, 2)],
  [(SNat.p 1, 4, 7, 4)],
  [(SNat.p 1, 0, 9, 6), (SNat.p 1, 6, 9, 0)],
  [(SNat.p 1, 2, 9, 4), (SNat.p 1, 4, 9, 2)],
  [(SNat.p 1, 0, 11, 4), (SNat.p 1, 4, 11, 0)],
  [(SNat.p 1, 2, 11, 2)],
  [(SNat.p 1, 0, 13, 2), (SNat.p 1, 2, 13, 0)],
  [(SNat.p 1, 0, 15, 0)],
  [(SNat.p 1, 0, 1, 16), (SNat.p 1, 16, 1, 0)],
  [(SNat.p 1, 2, 1, 14), (SNat.p 1, 14, 1, 2)],
  [(SNat.p 1, 4, 1, 12), (SNat.p 1, 12, 1, 4)],
  [(SNat.p 1, 6, 1, 10), (SNat.p 1, 10, 1, 6)],
  [(SNat.p 1, 8, 1, 8)],
  [(SNat.p 1, 0, 3, 14), (SNat.p 1, 14, 3, 0)],
  [(SNat.p 1, 2, 3, 12), (SNat.p 1, 12, 3, 2)],
  [(SNat.p 1, 4, 3, 10), (SNat.p 1, 10, 3, 4)],
  [(SNat.p 1, 6, 3, 8), (SNat.p 1, 8, 3, 6)],
  [(SNat.p 1, 0, 5, 12), (SNat.p 1, 12, 5, 0)],
  [(SNat.p 1, 2, 5, 10), (SNat.p 1, 10, 5, 2)],
  [(SNat.p 1, 4, 5, 8), (SNat.p 1, 8, 5, 4)],
  [(SNat.p 1, 6, 5, 6)],
  [(SNat.p 1, 0, 7, 10), (SNat.p 1, 10, 7, 0)],
  [(SNat.p 1, 2, 7, 8), (SNat.p 1, 8, 7, 2)],
  [(SNat.p 1, 4, 7, 6), (SNat.p 1, 6, 7, 4)],
  [(SNat.p 1, 0, 9, 8), (SNat.p 1, 8, 9, 0)],
  [(SNat.p 1, 2, 9, 6), (SNat.p 1, 6, 9, 2)],
  [(SNat.p 1, 4, 9, 4)],
  [(SNat.p 1, 0, 11, 6), (SNat.p 1, 6, 11, 0)],
  [(SNat.p 1, 2, 11, 4), (SNat.p 1, 4, 11, 2)],
  [(SNat.p 1, 0, 13, 4), (SNat.p 1, 4, 13, 0)],
  [(SNat.p 1, 2, 13, 2)],
  [(SNat.p 1, 0, 15, 2), (SNat.p 1, 2, 15, 0)],
  [(SNat.p 1, 0, 17, 0)]
]

def B_T1u_2 : List (List BasisTerm) :=
[
  [(SNat.p 1, 0, 0, 1)],
  [(SNat.p 1, 2, 0, 1), (SNat.p 1, 0, 2, 1)],
  [(SNat.p 1, 0, 0, 3)],
  [(SNat.p 1, 4, 0, 1), (SNat.p 1, 0, 4, 1)],
  [(SNat.p 1, 2, 2, 1)],
  [(SNat.p 1, 2, 0, 3), (SNat.p 1, 0, 2, 3)],
  [(SNat.p 1, 0, 0, 5)],
  [(SNat.p 1, 6, 0, 1), (SNat.p 1, 0, 6, 1)],
  [(SNat.p 1, 4, 2, 1), (SNat.p 1, 2, 4, 1)],
  [(SNat.p 1, 4, 0, 3), (SNat.p 1, 0, 4, 3)],
  [(SNat.p 1, 2, 2, 3)],
  [(SNat.p 1, 2, 0, 5), (SNat.p 1, 0, 2, 5)],
  [(SNat.p 1, 0, 0, 7)],
  [(SNat.p 1, 8, 0, 1), (SNat.p 1, 0, 8, 1)],
  [(SNat.p 1, 6, 2, 1), (SNat.p 1, 2, 6, 1)],
  [(SNat.p 1, 4, 4, 1)],
  [(SNat.p 1, 6, 0, 3), (SNat.p 1, 0, 6, 3)],
  [(SNat.p 1, 4, 2, 3), (SNat.p 1, 2, 4, 3)],
  [(SNat.p 1, 4, 0, 5), (SNat.p 1, 0, 4, 5)],
  [(SNat.p 1, 2, 2, 5)],
  [(SNat.p 1, 2, 0, 7), (SNat.p 1, 0, 2, 7)],
  [(SNat.p 1, 0, 0, 9)],
  [(SNat.p 1, 10, 0, 1), (SNat.p 1, 0, 10, 1)],
  [(SNat.p 1, 8, 2, 1), (SNat.p 1, 2, 8, 1)],
  [(SNat.p 1, 6, 4, 1), (SNat.p 1, 4, 6, 1)],
  [(SNat.p 1, 8, 0, 3), (SNat.p 1, 0, 8, 3)],
  [(SNat.p 1, 6, 2, 3), (SNat.p 1, 2, 6, 3)],
  [(SNat.p 1, 4, 4, 3)],
  [(SNat.p 1, 6, 0, 5), (SNat.p 1, 0, 6, 5)],
  [(SNat.p 1, 4, 2, 5), (SNat.p 1, 2, 4, 5)],
  [(SNat.p 1, 4, 0, 7), (SNat.p 1, 0, 4, 7)],
  [(SNat.p 1, 2, 2, 7)],
  [(SNat.p 1, 2, 0, 9), (SNat.p 1, 0, 2, 9)],
  [(SNat.p 1, 0, 0, 11)],
  [(SNat.p 1, 12, 0, 1), (SNat.p 1, 0, 12, 1)],
  [(SNat.p 1, 10, 2, 1), (SNat.p 1, 2, 10, 1)],
  [(SNat.p 1, 8, 4, 1), (SNat.p 1, 4, 8, 1)],
  [(SNat.p 1, 6, 6, 1)],
  [(SNat.p 1, 10, 0, 3), (SNat.p 1, 0, 10, 3)],
  [(SNat.p 1, 8, 2, 3), (SNat.p 1, 2, 8, 3)],
  [(SNat.p 1, 6, 4, 3), (SNat.p 1, 4, 6, 3)],
  [(SNat.p 1, 8, 0, 5), (SNat.p 1, 0, 8, 5)],
  [(SNat.p 1, 6, 2, 5), (SNat.p 1, 2, 6, 5)],
  [(SNat.p 1, 4, 4, 5)],
  [(SNat.p 1, 6, 0, 7), (SNat.p 1, 0, 6, 7)],
  [(SNat.p 1, 4, 2, 7), (SNat.p 1, 2, 4, 7)],
  [(SNat.p 1, 4, 0, 9), (SNat.p 1, 0, 4, 9)],
  [(SNat.p 1, 2, 2, 9)],
  [(SNat.p 1, 2, 0, 11), (SNat.p 1, 0, 2, 11)],
  [(SNat.p 1, 0, 0, 13)],
  [(SNat.p 1, 14, 0, 1), (SNat.p 1, 0, 14, 1)],
  [(SNat.p 1, 12, 2, 1), (SNat.p 1, 2, 12, 1)],
  [(SNat.p 1, 10, 4, 1), (SNat.p 1, 4, 10, 1)],
  [(SNat.p 1, 8, 6, 1), (SNat.p 1, 6, 8, 1)],
  [(SNat.p 1, 12, 0, 3), (SNat.p 1, 0, 12, 3)],
  [(SNat.p 1, 10, 2, 3), (SNat.p 1, 2, 10, 3)],
  [(SNat.p 1, 8, 4, 3), (SNat.p 1, 4, 8, 3)],
  [(SNat.p 1, 6, 6, 3)],
  [(SNat.p 1, 10, 0, 5), (SNat.p 1, 0, 10, 5)],
  [(SNat.p 1, 8, 2, 5), (SNat.p 1, 2, 8, 5)],
  [(SNat.p 1, 6, 4, 5), (SNat.p 1, 4, 6, 5)],
  [(SNat.p 1, 8, 0, 7), (SNat.p 1, 0, 8, 7)],
  [(SNat.p 1, 6, 2, 7), (SNat.p 1, 2, 6, 7)],
  [(SNat.p 1, 4, 4, 7)],
  [(SNat.p 1, 6, 0, 9), (SNat.p 1, 0, 6, 9)],
  [(SNat.p 1, 4, 2, 9), (SNat.p 1, 2, 4, 9)],
  [(SNat.p 1, 4, 0, 11), (SNat.p 1, 0, 4, 11)],
  [(SNat.p 1, 2, 2, 11)],
  [(SNat.p 1, 2, 0, 13), (SNat.p 1, 0, 2, 13)],
  [(SNat.p 1, 0, 0, 15)],
  [(SNat.p 1, 16, 0, 1), (SNat.p 1, 0, 16, 1)],
  [(SNat.p 1, 14, 2, 1), (SNat.p 1, 2, 14, 1)],
  [(SNat.p 1, 12, 4, 1), (SNat.p 1, 4, 12, 1)],
  [(SNat.p 1, 10, 6, 1), (SNat.p 1, 6, 10, 1)],
  [(SNat.p 1, 8, 8, 1)],
  [(SNat.p 1, 14, 0, 3), (SNat.p 1, 0, 14, 3)],
  [(SNat.p 1, 12, 2, 3), (SNat.p 1, 2, 12, 3)],
  [(SNat.p 1, 10, 4, 3), (SNat.p 1, 4, 10, 3)],
  [(SNat.p 1, 8, 6, 3), (SNat.p 1, 6, 8, 3)],
  [(SNat.p 1, 12, 0, 5), (SNat.p 1, 0, 12, 5)],
  [(SNat.p 1, 10, 2, 5), (SNat.p 1, 2, 10, 5)],
  [(SNat.p 1, 8, 4, 5), (SNat.p 1, 4, 8, 5)],
  [(SNat.p 1, 6, 6, 5)],
  [(SNat.p 1, 10, 0, 7), (SNat.p 1, 0, 10, 7)],
  [(SNat.p 1, 8, 2, 7), (SNat.p 1, 2, 8, 7)],
  [(SNat.p 1, 6, 4, 7), (SNat.p 1, 4, 6, 7)],
  [(SNat.p 1, 8, 0, 9), (SNat.p 1, 0, 8, 9)],
  [(SNat.p 1, 6, 2, 9), (SNat.p 1, 2, 6, 9)],
  [(SNat.p 1, 4, 4, 9)],
  [(SNat.p 1, 6, 0, 11), (SNat.p 1, 0, 6, 11)],
  [(SNat.p 1, 4, 2, 11), (SNat.p 1, 2, 4, 11)],
  [(SNat.p 1, 4, 0, 13), (SNat.p 1, 0, 4, 13)],
  [(SNat.p 1, 2, 2, 13)],
  [(SNat.p 1, 2, 0, 15), (SNat.p 1, 0, 2, 15)],
  [(SNat.p 1, 0, 0, 17)]
]

def B_T2u_0 : List (List BasisTerm) :=
[
  [(SNat.p 1, 1, 2, 0), (SNat.m 1, 1, 0, 2)],
  [(SNat.p 1, 1, 4, 0), (SNat.m 1, 1, 0, 4)],
  [(SNat.p 1, 3, 2, 0), (SNat.m 1, 3, 0, 2)],
  [(SNat.p 1, 1, 6, 0), (SNat.m 1, 1, 0, 6)],
  [(SNat.p 1, 1, 4, 2), (SNat.m 1, 1, 2, 4)],
  [(SNat.p 1, 3, 4, 0), (SNat.m 1, 3, 0, 4)],
  [(SNat.p 1, 5, 2, 0), (SNat.m 1, 5, 0, 2)],
  [(SNat.p 1, 1, 8, 0), (SNat.m 1, 1, 0, 8)],
  [(SNat.p 1, 1, 6, 2), (SNat.m 1, 1, 2, 6)],
  [(SNat.p 1, 3, 6, 0), (SNat.m 1, 3, 0, 6)],
  [(SNat.p 1, 3, 4, 2), (SNat.m 1, 3, 2, 4)],
  [(SNat.p 1, 5, 4, 0), (SNat.m 1, 5, 0, 4)],
  [(SNat.p 1, 7, 2, 0), (SNat.m 1, 7, 0, 2)],
  [(SNat.p 1, 1, 10, 0), (SNat.m 1, 1, 0, 10)],
  [(SNat.p 1, 1, 8, 2), (SNat.m 1, 1, 2, 8)],
  [(SNat.p 1, 1, 6, 4), (SNat.m 1, 1, 4, 6)],
  [(SNat.p 1, 3, 8, 0), (SNat.m 1, 3, 0, 8)],
  [(SNat.p 1, 3, 6, 2), (SNat.m 1, 3, 2, 6)],
  [(SNat.p 1, 5, 6, 0), (SNat.m 1, 5, 0, 6)],
  [(SNat.p 1, 5, 4, 2), (SNat.m 1, 5, 2, 4)],
  [(SNat.p 1, 7, 4, 0), (SNat.m 1, 7, 0, 4)],
  [(SNat.p 1, 9, 2, 0), (SNat.m 1, 9, 0, 2)],
  [(SNat.p 1, 1, 12, 0), (SNat.m 1, 1, 0, 12)],
  [(SNat.p 1, 1, 10, 2), (SNat.m 1, 1, 2, 10)],
  [(SNat.p 1, 1, 8, 4), (SNat.m 1, 1, 4, 8)],
  [(SNat.p 1, 3, 10, 0), (SNat.m 1, 3, 0, 10)],
  [(SNat.p 1, 3, 8, 2), (SNat.m 1, 3, 2, 8)],
  [(SNat.p 1, 3, 6, 4), (SNat.m 1, 3, 4, 6)],
  [(SNat.p 1, 5, 8, 0), (SNat.m 1, 5, 0, 8)],
  [(SNat.p 1, 5, 6, 2), (SNat.m 1, 5, 2, 6)],
  [(SNat.p 1, 7, 6, 0), (SNat.m 1, 7, 0, 6)],
  [(SNat.p 1, 7, 4, 2), (SNat.m 1, 7, 2, 4)],
  [(SNat.p 1, 9, 4, 0), (SNat.m 1, 9, 0, 4)],
  [(SNat.p 1, 11, 2, 0), (SNat.m 1, 11, 0, 2)],
  [(SNat.p 1, 1, 14, 0), (SNat.m 1, 1, 0, 14)],
  [(SNat.p 1, 1, 12, 2), (SNat.m 1, 1, 2, 12)],
  [(SNat.p 1, 1, 10, 4), (SNat.m 1, 1, 4, 10)],
  [(SNat.p 1, 1, 8, 6), (SNat.m 1, 1, 6, 8)],
  [(SNat.p 1, 3, 12, 0), (SNat.m 1, 3, 0, 12)],
  [(SNat.p 1, 3, 10, 2), (SNat.m 1, 3, 2, 10)],
  [(SNat.p 1, 3, 8, 4), (SNat.m 1, 3, 4, 8)],
  [(SNat.p 1, 5, 10, 0), (SNat.m 1, 5, 0, 10)],
  [(SNat.p 1, 5, 8, 2), (SNat.m 1, 5, 2, 8)],
  [(SNat.p 1, 5, 6, 4), (SNat.m 1, 5, 4, 6)],
  [(SNat.p 1, 7, 8, 0), (SNat.m 1, 7, 0, 8)],
  [(SNat.p 1, 7, 6, 2), (SNat.m 1, 7, 2, 6)],
  [(SNat.p 1, 9, 6, 0), (SNat.m 1, 9, 0, 6)],
  [(SNat.p 1, 9, 4, 2), (SNat.m 1, 9, 2, 4)],
  [(SNat.p 1, 11, 4, 0), (SNat.m 1, 11, 0, 4)],
  [(SNat.p 1, 13, 2, 0), (SNat.m 1, 13, 0, 2)],
  [(SNat.p 1, 1, 16, 0), (SNat.m 1, 1, 0, 16)],
  [(SNat.p 1, 1, 14, 2), (SNat.m 1, 1, 2, 14)],
  [(SNat.p 1, 1, 12, 4), (SNat.m 1, 1, 4, 12)],
  [(SNat.p 1, 1, 10, 6), (SNat.m 1, 1, 6, 10)],
  [(SNat.p 1, 3, 14, 0), (SNat.m 1, 3, 0, 14)],
  [(SNat.p 1, 3, 12, 2), (SNat.m 1, 3, 2, 12)],
  [(SNat.p 1, 3, 10, 4), (SNat.m 1, 3, 4, 10)],
  [(SNat.p 1, 3, 8, 6), (SNat.m 1, 3, 6, 8)],
  [(SNat.p 1, 5, 12, 0), (SNat.m 1, 5, 0, 12)],
  [(SNat.p 1, 5, 10, 2), (SNat.m 1, 5, 2, 10)],
  [(SNat.p 1, 5, 8, 4), (SNat.m 1, 5, 4, 8)],
  [(SNat.p 1, 7, 10, 0), (SNat.m 1, 7, 0, 10)],
  [(SNat.p 1, 7, 8, 2), (SNat.m 1, 7, 2, 8)],
  [(SNat.p 1, 7, 6, 4), (SNat.m 1, 7, 4, 6)],
  [(SNat.p 1, 9, 8, 0), (SNat.m 1, 9, 0, 8)],
  [(SNat.p 1, 9, 6, 2), (SNat.m 1, 9, 2, 6)],
  [(SNat.p 1, 11, 6, 0), (SNat.m 1, 11, 0, 6)],
  [(SNat.p 1, 11, 4, 2), (SNat.m 1, 11, 2, 4)],
  [(SNat.p 1, 13, 4, 0), (SNat.m 1, 13, 0, 4)],
  [(SNat.p 1, 15, 2, 0), (SNat.m 1, 15, 0, 2)]
]

def B_T2u_1 : List (List BasisTerm) :=
[
  [(SNat.p 1, 0, 1, 2), (SNat.m 1, 2, 1, 0)],
  [(SNat.p 1, 0, 1, 4), (SNat.m 1, 4, 1, 0)],
  [(SNat.p 1, 0, 3, 2), (SNat.m 1, 2, 3, 0)],
  [(SNat.p 1, 0, 1, 6), (SNat.m 1, 6, 1, 0)],
  [(SNat.p 1, 2, 1, 4), (SNat.m 1, 4, 1, 2)],
  [(SNat.p 1, 0, 3, 4), (SNat.m 1, 4, 3, 0)],
  [(SNat.p 1, 0, 5, 2), (SNat.m 1, 2, 5, 0)],
  [(SNat.p 1, 0, 1, 8), (SNat.m 1, 8, 1, 0)],
  [(SNat.p 1, 2, 1, 6), (SNat.m 1, 6, 1, 2)],
  [(SNat.p 1, 0, 3, 6), (SNat.m 1, 6, 3, 0)],
  [(SNat.p 1, 2, 3, 4), (SNat.m 1, 4, 3, 2)],
  [(SNat.p 1, 0, 5, 4), (SNat.m 1, 4, 5, 0)],
  [(SNat.p 1, 0, 7, 2), (SNat.m 1, 2, 7, 0)],
  [(SNat.p 1, 0, 1, 10), (SNat.m 1, 10, 1, 0)],
  [(SNat.p 1, 2, 1, 8), (SNat.m 1, 8, 1, 2)],
  [(SNat.p 1, 4, 1, 6), (SNat.m 1, 6, 1, 4)],
  [(SNat.p 1, 0, 3, 8), (SNat.m 1, 8, 3, 0)],
  [(SNat.p 1, 2, 3, 6), (SNat.m 1, 6, 3, 2)],
  [(SNat.p 1, 0, 5, 6), (SNat.m 1, 6, 5, 0)],
  [(SNat.p 1, 2, 5, 4), (SNat.m 1, 4, 5, 2)],
  [(SNat.p 1, 0, 7, 4), (SNat.m 1, 4, 7, 0)],
  [(SNat.p 1, 0, 9, 2), (SNat.m 1, 2, 9, 0)],
  [(SNat.p 1, 0, 1, 12), (SNat.m 1, 12, 1, 0)],
  [(SNat.p 1, 2, 1, 10), (SNat.m 1, 10, 1, 2)],
  [(SNat.p 1, 4, 1, 8), (SNat.m 1, 8, 1, 4)],
  [(SNat.p 1, 0, 3, 10), (SNat.m 1, 10, 3, 0)],
  [(SNat.p 1, 2, 3, 8), (SNat.m 1, 8, 3, 2)],
  [(SNat.p 1, 4, 3, 6), (SNat.m 1, 6, 3, 4)],
  [(SNat.p 1, 0, 5, 8), (SNat.m 1, 8, 5, 0)],
  [(SNat.p 1, 2, 5, 6), (SNat.m 1, 6, 5, 2)],
  [(SNat.p 1, 0, 7, 6), (SNat.m 1, 6, 7, 0)],
  [(SNat.p 1, 2, 7, 4), (SNat.m 1, 4, 7, 2)],
  [(SNat.p 1, 0, 9, 4), (SNat.m 1, 4, 9, 0)],
  [(SNat.p 1, 0, 11, 2), (SNat.m 1, 2, 11, 0)],
  [(SNat.p 1, 0, 1, 14), (SNat.m 1, 14, 1, 0)],
  [(SNat.p 1, 2, 1, 12), (SNat.m 1, 12, 1, 2)],
  [(SNat.p 1, 4, 1, 10), (SNat.m 1, 10, 1, 4)],
  [(SNat.p 1, 6, 1, 8), (SNat.m 1, 8, 1, 6)],
  [(SNat.p 1, 0, 3, 12), (SNat.m 1, 12, 3, 0)],
  [(SNat.p 1, 2, 3, 10), (SNat.m 1, 10, 3, 2)],
  [(SNat.p 1, 4, 3, 8), (SNat.m 1, 8, 3, 4)],
  [(SNat.p 1, 0, 5, 10), (SNat.m 1, 10, 5, 0)],
  [(SNat.p 1, 2, 5, 8), (SNat.m 1, 8, 5, 2)],
  [(SNat.p 1, 4, 5, 6), (SNat.m 1, 6, 5, 4)],
  [(SNat.p 1, 0, 7, 8), (SNat.m 1, 8, 7, 0)],
  [(SNat.p 1, 2, 7, 6), (SNat.m 1, 6, 7, 2)],
  [(SNat.p 1, 0, 9, 6), (SNat.m 1, 6, 9, 0)],
  [(SNat.p 1, 2, 9, 4), (SNat.m 1, 4, 9, 2)],
  [(SNat.p 1, 0, 11, 4), (SNat.m 1, 4, 11, 0)],
  [(SNat.p 1, 0, 13, 2), (SNat.m 1, 2, 13, 0)],
  [(SNat.p 1, 0, 1, 16), (SNat.m 1, 16, 1, 0)],
  [(SNat.p 1, 2, 1, 14), (SNat.m 1, 14, 1, 2)],
  [(SNat.p 1, 4, 1, 12), (SNat.m 1, 12, 1, 4)],
  [(SNat.p 1, 6, 1, 10), (SNat.m 1, 10, 1, 6)],
  [(SNat.p 1, 0, 3, 14), (SNat.m 1, 14, 3, 0)],
  [(SNat.p 1, 2, 3, 12), (SNat.m 1, 12, 3, 2)],
  [(SNat.p 1, 4, 3, 10), (SNat.m 1, 10, 3, 4)],
  [(SNat.p 1, 6, 3, 8), (SNat.m 1, 8, 3, 6)],
  [(SNat.p 1, 0, 5, 12), (SNat.m 1, 12, 5, 0)],
  [(SNat.p 1, 2, 5, 10), (SNat.m 1, 10, 5, 2)],
  [(SNat.p 1, 4, 5, 8), (SNat.m 1, 8, 5, 4)],
  [(SNat.p 1, 0, 7, 10), (SNat.m 1, 10, 7, 0)],
  [(SNat.p 1, 2, 7, 8), (SNat.m 1, 8, 7, 2)],
  [(SNat.p 1, 4, 7, 6), (SNat.m 1, 6, 7, 4)],
  [(SNat.p 1, 0, 9, 8), (SNat.m 1, 8, 9, 0)],
  [(SNat.p 1, 2, 9, 6), (SNat.m 1, 6, 9, 2)],
  [(SNat.p 1, 0, 11, 6), (SNat.m 1, 6, 11, 0)],
  [(SNat.p 1, 2, 11, 4), (SNat.m 1, 4, 11, 2)],
  [(SNat.p 1, 0, 13, 4), (SNat.m 1, 4, 13, 0)],
  [(SNat.p 1, 0, 15, 2), (SNat.m 1, 2, 15, 0)]
]

def B_T2u_2 : List (List BasisTerm) :=
[
  [(SNat.p 1, 2, 0, 1), (SNat.m 1, 0, 2, 1)],
  [(SNat.p 1, 4, 0, 1), (SNat.m 1, 0, 4, 1)],
  [(SNat.p 1, 2, 0, 3), (SNat.m 1, 0, 2, 3)],
  [(SNat.p 1, 6, 0, 1), (SNat.m 1, 0, 6, 1)],
  [(SNat.p 1, 4, 2, 1), (SNat.m 1, 2, 4, 1)],
  [(SNat.p 1, 4, 0, 3), (SNat.m 1, 0, 4, 3)],
  [(SNat.p 1, 2, 0, 5), (SNat.m 1, 0, 2, 5)],
  [(SNat.p 1, 8, 0, 1), (SNat.m 1, 0, 8, 1)],
  [(SNat.p 1, 6, 2, 1), (SNat.m 1, 2, 6, 1)],
  [(SNat.p 1, 6, 0, 3), (SNat.m 1, 0, 6, 3)],
  [(SNat.p 1, 4, 2, 3), (SNat.m 1, 2, 4, 3)],
  [(SNat.p 1, 4, 0, 5), (SNat.m 1, 0, 4, 5)],
  [(SNat.p 1, 2, 0, 7), (SNat.m 1, 0, 2, 7)],
  [(SNat.p 1, 10, 0, 1), (SNat.m 1, 0, 10, 1)],
  [(SNat.p 1, 8, 2, 1), (SNat.m 1, 2, 8, 1)],
  [(SNat.p 1, 6, 4, 1), (SNat.m 1, 4, 6, 1)],
  [(SNat.p 1, 8, 0, 3), (SNat.m 1, 0, 8, 3)],
  [(SNat.p 1, 6, 2, 3), (SNat.m 1, 2, 6, 3)],
  [(SNat.p 1, 6, 0, 5), (SNat.m 1, 0, 6, 5)],
  [(SNat.p 1, 4, 2, 5), (SNat.m 1, 2, 4, 5)],
  [(SNat.p 1, 4, 0, 7), (SNat.m 1, 0, 4, 7)],
  [(SNat.p 1, 2, 0, 9), (SNat.m 1, 0, 2, 9)],
  [(SNat.p 1, 12, 0, 1), (SNat.m 1, 0, 12, 1)],
  [(SNat.p 1, 10, 2, 1), (SNat.m 1, 2, 10, 1)],
  [(SNat.p 1, 8, 4, 1), (SNat.m 1, 4, 8, 1)],
  [(SNat.p 1, 10, 0, 3), (SNat.m 1, 0, 10, 3)],
  [(SNat.p 1, 8, 2, 3), (SNat.m 1, 2, 8, 3)],
  [(SNat.p 1, 6, 4, 3), (SNat.m 1, 4, 6, 3)],
  [(SNat.p 1, 8, 0, 5), (SNat.m 1, 0, 8, 5)],
  [(SNat.p 1, 6, 2, 5), (SNat.m 1, 2, 6, 5)],
  [(SNat.p 1, 6, 0, 7), (SNat.m 1, 0, 6, 7)],
  [(SNat.p 1, 4, 2, 7), (SNat.m 1, 2, 4, 7)],
  [(SNat.p 1, 4, 0, 9), (SNat.m 1, 0, 4, 9)],
  [(SNat.p 1, 2, 0, 11), (SNat.m 1, 0, 2, 11)],
  [(SNat.p 1, 14, 0, 1), (SNat.m 1, 0, 14, 1)],
  [(SNat.p 1, 12, 2, 1), (SNat.m 1, 2, 12, 1)],
  [(SNat.p 1, 10, 4, 1), (SNat.m 1, 4, 10, 1)],
  [(SNat.p 1, 8, 6, 1), (SNat.m 1, 6, 8, 1)],
  [(SNat.p 1, 12, 0, 3), (SNat.m 1, 0, 12, 3)],
  [(SNat.p 1, 10, 2, 3), (SNat.m 1, 2, 10, 3)],
  [(SNat.p 1, 8, 4, 3), (SNat.m 1, 4, 8, 3)],
  [(SNat.p 1, 10, 0, 5), (SNat.m 1, 0, 10, 5)],
  [(SNat.p 1, 8, 2, 5), (SNat.m 1, 2, 8, 5)],
  [(SNat.p 1, 6, 4, 5), (SNat.m 1, 4, 6, 5)],
  [(SNat.p 1, 8, 0, 7), (SNat.m 1, 0, 8, 7)],
  [(SNat.p 1, 6, 2, 7), (SNat.m 1, 2, 6, 7)],
  [(SNat.p 1, 6, 0, 9), (SNat.m 1, 0, 6, 9)],
  [(SNat.p 1, 4, 2, 9), (SNat.m 1, 2, 4, 9)],
  [(SNat.p 1, 4, 0, 11), (SNat.m 1, 0, 4, 11)],
  [(SNat.p 1, 2, 0, 13), (SNat.m 1, 0, 2, 13)],
  [(SNat.p 1, 16, 0, 1), (SNat.m 1, 0, 16, 1)],
  [(SNat.p 1, 14, 2, 1), (SNat.m 1, 2, 14, 1)],
  [(SNat.p 1, 12, 4, 1), (SNat.m 1, 4, 12, 1)],
  [(SNat.p 1, 10, 6, 1), (SNat.m 1, 6, 10, 1)],
  [(SNat.p 1, 14, 0, 3), (SNat.m 1, 0, 14, 3)],
  [(SNat.p 1, 12, 2, 3), (SNat.m 1, 2, 12, 3)],
  [(SNat.p 1, 10, 4, 3), (SNat.m 1, 4, 10, 3)],
  [(SNat.p 1, 8, 6, 3), (SNat.m 1, 6, 8, 3)],
  [(SNat.p 1, 12, 0, 5), (SNat.m 1, 0, 12, 5)],
  [(SNat.p 1, 10, 2, 5), (SNat.m 1, 2, 10, 5)],
  [(SNat.p 1, 8, 4, 5), (SNat.m 1, 4, 8, 5)],
  [(SNat.p 1, 10, 0, 7), (SNat.m 1, 0, 10, 7)],
  [(SNat.p 1, 8, 2, 7), (SNat.m 1, 2, 8, 7)],
  [(SNat.p 1, 6, 4, 7), (SNat.m 1, 4, 6, 7)],
  [(SNat.p 1, 8, 0, 9), (SNat.m 1, 0, 8, 9)],
  [(SNat.p 1, 6, 2, 9), (SNat.m 1, 2, 6, 9)],
  [(SNat.p 1, 6, 0, 11), (SNat.m 1, 0, 6, 11)],
  [(SNat.p 1, 4, 2, 11), (SNat.m 1, 2, 4, 11)],
  [(SNat.p 1, 4, 0, 13), (SNat.m 1, 0, 4, 13)],
  [(SNat.p 1, 2, 0, 15), (SNat.m 1, 0, 2, 15)]
]

def B_T2g_0 : List (List BasisTerm) :=
[
  [(SNat.p 1, 0, 1, 1)],
  [(SNat.p 1, 0, 3, 1), (SNat.p 1, 0, 1, 3)],
  [(SNat.p 1, 2, 1, 1)],
  [(SNat.p 1, 0, 5, 1), (SNat.p 1, 0, 1, 5)],
  [(SNat.p 1, 0, 3, 3)],
  [(SNat.p 1, 2, 3, 1), (SNat.p 1, 2, 1, 3)],
  [(SNat.p 1, 4, 1, 1)],
  [(SNat.p 1, 0, 7, 1), (SNat.p 1, 0, 1, 7)],
  [(SNat.p 1, 0, 5, 3), (SNat.p 1, 0, 3, 5)],
  [(SNat.p 1, 2, 5, 1), (SNat.p 1, 2, 1, 5)],
  [(SNat.p 1, 2, 3, 3)],
  [(SNat.p 1, 4, 3, 1), (SNat.p 1, 4, 1, 3)],
  [(SNat.p 1, 6, 1, 1)],
  [(SNat.p 1, 0, 9, 1), (SNat.p 1, 0, 1, 9)],
  [(SNat.p 1, 0, 7, 3), (SNat.p 1, 0, 3, 7)],
  [(SNat.p 1, 0, 5, 5)],
  [(SNat.p 1, 2, 7, 1), (SNat.p 1, 2, 1, 7)],
  [(SNat.p 1, 2, 5, 3), (SNat.p 1, 2, 3, 5)],
  [(SNat.p 1, 4, 5, 1), (SNat.p 1, 4, 1, 5)],
  [(SNat.p 1, 4, 3, 3)],
  [(SNat.p 1, 6, 3, 1), (SNat.p 1, 6, 1, 3)],
  [(SNat.p 1, 8, 1, 1)],
  [(SNat.p 1, 0, 11, 1), (SNat.p 1, 0, 1, 11)],
  [(SNat.p 1, 0, 9, 3), (SNat.p 1, 0, 3, 9)],
  [(SNat.p 1, 0, 7, 5), (SNat.p 1, 0, 5, 7)],
  [(SNat.p 1, 2, 9, 1), (SNat.p 1, 2, 1, 9)],
  [(SNat.p 1, 2, 7, 3), (SNat.p 1, 2, 3, 7)],
  [(SNat.p 1, 2, 5, 5)],
  [(SNat.p 1, 4, 7, 1), (SNat.p 1, 4, 1, 7)],
  [(SNat.p 1, 4, 5, 3), (SNat.p 1, 4, 3, 5)],
  [(SNat.p 1, 6, 5, 1), (SNat.p 1, 6, 1, 5)],
  [(SNat.p 1, 6, 3, 3)],
  [(SNat.p 1, 8, 3, 1), (SNat.p 1, 8, 1, 3)],
  [(SNat.p 1, 10, 1, 1)],
  [(SNat.p 1, 0, 13, 1), (SNat.p 1, 0, 1, 13)],
  [(SNat.p 1, 0, 11, 3), (SNat.p 1, 0, 3, 11)],
  [(SNat.p 1, 0, 9, 5), (SNat.p 1, 0, 5, 9)],
  [(SNat.p 1, 0, 7, 7)],
  [(SNat.p 1, 2, 11, 1), (SNat.p 1, 2, 1, 11)],
  [(SNat.p 1, 2, 9, 3), (SNat.p 1, 2, 3, 9)],
  [(SNat.p 1, 2, 7, 5), (SNat.p 1, 2, 5, 7)],
  [(SNat.p 1, 4, 9, 1), (SNat.p 1, 4, 1, 9)],
  [(SNat.p 1, 4, 7, 3), (SNat.p 1, 4, 3, 7)],
  [(SNat.p 1, 4, 5, 5)],
  [(SNat.p 1, 6, 7, 1), (SNat.p 1, 6, 1, 7)],
  [(SNat.p 1, 6, 5, 3), (SNat.p 1, 6, 3, 5)],
  [(SNat.p 1, 8, 5, 1), (SNat.p 1, 8, 1, 5)],
  [(SNat.p 1, 8, 3, 3)],
  [(SNat.p 1, 10, 3, 1), (SNat.p 1, 10, 1, 3)],
  [(SNat.p 1, 12, 1, 1)],
  [(SNat.p 1, 0, 15, 1), (SNat.p 1, 0, 1, 15)],
  [(SNat.p 1, 0, 13, 3), (SNat.p 1, 0, 3, 13)],
  [(SNat.p 1, 0, 11, 5), (SNat.p 1, 0, 5, 11)],
  [(SNat.p 1, 0, 9, 7), (SNat.p 1, 0, 7, 9)],
  [(SNat.p 1, 2, 13, 1), (SNat.p 1, 2, 1, 13)],
  [(SNat.p 1, 2, 11, 3), (SNat.p 1, 2, 3, 11)],
  [(SNat.p 1, 2, 9, 5), (SNat.p 1, 2, 5, 9)],
  [(SNat.p 1, 2, 7, 7)],
  [(SNat.p 1, 4, 11, 1), (SNat.p 1, 4, 1, 11)],
  [(SNat.p 1, 4, 9, 3), (SNat.p 1, 4, 3, 9)],
  [(SNat.p 1, 4, 7, 5), (SNat.p 1, 4, 5, 7)],
  [(SNat.p 1, 6, 9, 1), (SNat.p 1, 6, 1, 9)],
  [(SNat.p 1, 6, 7, 3), (SNat.p 1, 6, 3, 7)],
  [(SNat.p 1, 6, 5, 5)],
  [(SNat.p 1, 8, 7, 1), (SNat.p 1, 8, 1, 7)],
  [(SNat.p 1, 8, 5, 3), (SNat.p 1, 8, 3, 5)],
  [(SNat.p 1, 10, 5, 1), (SNat.p 1, 10, 1, 5)],
  [(SNat.p 1, 10, 3, 3)],
  [(SNat.p 1, 12, 3, 1), (SNat.p 1, 12, 1, 3)],
  [(SNat.p 1, 14, 1, 1)]
]

def B_T2g_1 : List (List BasisTerm) :=
[
  [(SNat.p 1, 1, 0, 1)],
  [(SNat.p 1, 1, 0, 3), (SNat.p 1, 3, 0, 1)],
  [(SNat.p 1, 1, 2, 1)],
  [(SNat.p 1, 1, 0, 5), (SNat.p 1, 5, 0, 1)],
  [(SNat.p 1, 3, 0, 3)],
  [(SNat.p 1, 1, 2, 3), (SNat.p 1, 3, 2, 1)],
  [(SNat.p 1, 1, 4, 1)],
  [(SNat.p 1, 1, 0, 7), (SNat.p 1, 7, 0, 1)],
  [(SNat.p 1, 3, 0, 5), (SNat.p 1, 5, 0, 3)],
  [(SNat.p 1, 1, 2, 5), (SNat.p 1, 5, 2, 1)],
  [(SNat.p 1, 3, 2, 3)],
  [(SNat.p 1, 1, 4, 3), (SNat.p 1, 3, 4, 1)],
  [(SNat.p 1, 1, 6, 1)],
  [(SNat.p 1, 1, 0, 9), (SNat.p 1, 9, 0, 1)],
  [(SNat.p 1, 3, 0, 7), (SNat.p 1, 7, 0, 3)],
  [(SNat.p 1, 5, 0, 5)],
  [(SNat.p 1, 1, 2, 7), (SNat.p 1, 7, 2, 1)],
  [(SNat.p 1, 3, 2, 5), (SNat.p 1, 5, 2, 3)],
  [(SNat.p 1, 1, 4, 5), (SNat.p 1, 5, 4, 1)],
  [(SNat.p 1, 3, 4, 3)],
  [(SNat.p 1, 1, 6, 3), (SNat.p 1, 3, 6, 1)],
  [(SNat.p 1, 1, 8, 1)],
  [(SNat.p 1, 1, 0, 11), (SNat.p 1, 11, 0, 1)],
  [(SNat.p 1, 3, 0, 9), (SNat.p 1, 9, 0, 3)],
  [(SNat.p 1, 5, 0, 7), (SNat.p 1, 7, 0, 5)],
  [(SNat.p 1, 1, 2, 9), (SNat.p 1, 9, 2, 1)],
  [(SNat.p 1, 3, 2, 7), (SNat.p 1, 7, 2, 3)],
  [(SNat.p 1, 5, 2, 5)],
  [(SNat.p 1, 1, 4, 7), (SNat.p 1, 7, 4, 1)],
  [(SNat.p 1, 3, 4, 5), (SNat.p 1, 5, 4, 3)],
  [(SNat.p 1, 1, 6, 5), (SNat.p 1, 5, 6, 1)],
  [(SNat.p 1, 3, 6, 3)],
  [(SNat.p 1, 1, 8, 3), (SNat.p 1, 3, 8, 1)],
  [(SNat.p 1, 1, 10, 1)],
  [(SNat.p 1, 1, 0, 13), (SNat.p 1, 13, 0, 1)],
  [(SNat.p 1, 3, 0, 11), (SNat.p 1, 11, 0, 3)],
  [(SNat.p 1, 5, 0, 9), (SNat.p 1, 9, 0, 5)],
  [(SNat.p 1, 7, 0, 7)],
  [(SNat.p 1, 1, 2, 11), (SNat.p 1, 11, 2, 1)],
  [(SNat.p 1, 3, 2, 9), (SNat.p 1, 9, 2, 3)],
  [(SNat.p 1, 5, 2, 7), (SNat.p 1, 7, 2, 5)],
  [(SNat.p 1, 1, 4, 9), (SNat.p 1, 9, 4, 1)],
  [(SNat.p 1, 3, 4, 7), (SNat.p 1, 7, 4, 3)],
  [(SNat.p 1, 5, 4, 5)],
  [(SNat.p 1, 1, 6, 7), (SNat.p 1, 7, 6, 1)],
  [(SNat.p 1, 3, 6, 5), (SNat.p 1, 5, 6, 3)],
  [(SNat.p 1, 1, 8, 5), (SNat.p 1, 5, 8, 1)],
  [(SNat.p 1, 3, 8, 3)],
  [(SNat.p 1, 1, 10, 3), (SNat.p 1, 3, 10, 1)],
  [(SNat.p 1, 1, 12, 1)],
  [(SNat.p 1, 1, 0, 15), (SNat.p 1, 15, 0, 1)],
  [(SNat.p 1, 3, 0, 13), (SNat.p 1, 13, 0, 3)],
  [(SNat.p 1, 5, 0, 11), (SNat.p 1, 11, 0, 5)],
  [(SNat.p 1, 7, 0, 9), (SNat.p 1, 9, 0, 7)],
  [(SNat.p 1, 1, 2, 13), (SNat.p 1, 13, 2, 1)],
  [(SNat.p 1, 3, 2, 11), (SNat.p 1, 11, 2, 3)],
  [(SNat.p 1, 5, 2, 9), (SNat.p 1, 9, 2, 5)],
  [(SNat.p 1, 7, 2, 7)],
  [(SNat.p 1, 1, 4, 11), (SNat.p 1, 11, 4, 1)],
  [(SNat.p 1, 3, 4, 9), (SNat.p 1, 9, 4, 3)],
  [(SNat.p 1, 5, 4, 7), (SNat.p 1, 7, 4, 5)],
  [(SNat.p 1, 1, 6, 9), (SNat.p 1, 9, 6, 1)],
  [(SNat.p 1, 3, 6, 7), (SNat.p 1, 7, 6, 3)],
  [(SNat.p 1, 5, 6, 5)],
  [(SNat.p 1, 1, 8, 7), (SNat.p 1, 7, 8, 1)],
  [(SNat.p 1, 3, 8, 5), (SNat.p 1, 5, 8, 3)],
  [(SNat.p 1, 1, 10, 5), (SNat.p 1, 5, 10, 1)],
  [(SNat.p 1, 3, 10, 3)],
  [(SNat.p 1, 1, 12, 3), (SNat.p 1, 3, 12, 1)],
  [(SNat.p 1, 1, 14, 1)]
]

def B_T2g_2 : List (List BasisTerm) :=
[
  [(SNat.p 1, 1, 1, 0)],
  [(SNat.p 1, 3, 1, 0), (SNat.p 1, 1, 3, 0)],
  [(SNat.p 1, 1, 1, 2)],
  [(SNat.p 1, 5, 1, 0), (SNat.p 1, 1, 5, 0)],
  [(SNat.p 1, 3, 3, 0)],
  [(SNat.p 1, 3, 1, 2), (SNat.p 1, 1, 3, 2)],
  [(SNat.p 1, 1, 1, 4)],
  [(SNat.p 1, 7, 1, 0), (SNat.p 1, 1, 7, 0)],
  [(SNat.p 1, 5, 3, 0), (SNat.p 1, 3, 5, 0)],
  [(SNat.p 1, 5, 1, 2), (SNat.p 1, 1, 5, 2)],
  [(SNat.p 1, 3, 3, 2)],
  [(SNat.p 1, 3, 1, 4), (SNat.p 1, 1, 3, 4)],
  [(SNat.p 1, 1, 1, 6)],
  [(SNat.p 1, 9, 1, 0), (SNat.p 1, 1, 9, 0)],
  [(SNat.p 1, 7, 3, 0), (SNat.p 1, 3, 7, 0)],
  [(SNat.p 1, 5, 5, 0)],
  [(SNat.p 1, 7, 1, 2), (SNat.p 1, 1, 7, 2)],
  [(SNat.p 1, 5, 3, 2), (SNat.p 1, 3, 5, 2)],
  [(SNat.p 1, 5, 1, 4), (SNat.p 1, 1, 5, 4)],
  [(SNat.p 1, 3, 3, 4)],
  [(SNat.p 1, 3, 1, 6), (SNat.p 1, 1, 3, 6)],
  [(SNat.p 1, 1, 1, 8)],
  [(SNat.p 1, 11, 1, 0), (SNat.p 1, 1, 11, 0)],
  [(SNat.p 1, 9, 3, 0), (SNat.p 1, 3, 9, 0)],
  [(SNat.p 1, 7, 5, 0), (SNat.p 1, 5, 7, 0)],
  [(SNat.p 1, 9, 1, 2), (SNat.p 1, 1, 9, 2)],
  [(SNat.p 1, 7, 3, 2), (SNat.p 1, 3, 7, 2)],
  [(SNat.p 1, 5, 5, 2)],
  [(SNat.p 1, 7, 1, 4), (SNat.p 1, 1, 7, 4)],
  [(SNat.p 1, 5, 3, 4), (SNat.p 1, 3, 5, 4)],
  [(SNat.p 1, 5, 1, 6), (SNat.p 1, 1, 5, 6)],
  [(SNat.p 1, 3, 3, 6)],
  [(SNat.p 1, 3, 1, 8), (SNat.p 1, 1, 3, 8)],
  [(SNat.p 1, 1, 1, 10)],
  [(SNat.p 1, 13, 1, 0), (SNat.p 1, 1, 13, 0)],
  [(SNat.p 1, 11, 3, 0), (SNat.p 1, 3, 11, 0)],
  [(SNat.p 1, 9, 5, 0), (SNat.p 1, 5, 9, 0)],
  [(SNat.p 1, 7, 7, 0)],
  [(SNat.p 1, 11, 1, 2), (SNat.p 1, 1, 11, 2)],
  [(SNat.p 1, 9, 3, 2), (SNat.p 1, 3, 9, 2)],
  [(SNat.p 1, 7, 5, 2), (SNat.p 1, 5, 7, 2)],
  [(SNat.p 1, 9, 1, 4), (SNat.p 1, 1, 9, 4)],
  [(SNat.p 1, 7, 3, 4), (SNat.p 1, 3, 7, 4)],
  [(SNat.p 1, 5, 5, 4)],
  [(SNat.p 1, 7, 1, 6), (SNat.p 1, 1, 7, 6)],
  [(SNat.p 1, 5, 3, 6), (SNat.p 1, 3, 5, 6)],
  [(SNat.p 1, 5, 1, 8), (SNat.p 1, 1, 5, 8)],
  [(SNat.p 1, 3, 3, 8)],
  [(SNat.p 1, 3, 1, 10), (SNat.p 1, 1, 3, 10)],
  [(SNat.p 1, 1, 1, 12)],
  [(SNat.p 1, 15, 1, 0), (SNat.p 1, 1, 15, 0)],
  [(SNat.p 1, 13, 3, 0), (SNat.p 1, 3, 13, 0)],
  [(SNat.p 1, 11, 5, 0), (SNat.p 1, 5, 11, 0)],
  [(SNat.p 1, 9, 7, 0), (SNat.p 1, 7, 9, 0)],
  [(SNat.p 1, 13, 1, 2), (SNat.p 1, 1, 13, 2)],
  [(SNat.p 1, 11, 3, 2), (SNat.p 1, 3, 11, 2)],
  [(SNat.p 1, 9, 5, 2), (SNat.p 1, 5, 9, 2)],
  [(SNat.p 1, 7, 7, 2)],
  [(SNat.p 1, 11, 1, 4), (SNat.p 1, 1, 11, 4)],
  [(SNat.p 1, 9, 3, 4), (SNat.p 1, 3, 9, 4)],
  [(SNat.p 1, 7, 5, 4), (SNat.p 1, 5, 7, 4)],
  [(SNat.p 1, 9, 1, 6), (SNat.p 1, 1, 9, 6)],
  [(SNat.p 1, 7, 3, 6), (SNat.p 1, 3, 7, 6)],
  [(SNat.p 1, 5, 5, 6)],
  [(SNat.p 1, 7, 1, 8), (SNat.p 1, 1, 7, 8)],
  [(SNat.p 1, 5, 3, 8), (SNat.p 1, 3, 5, 8)],
  [(SNat.p 1, 5, 1, 10), (SNat.p 1, 1, 5, 10)],
  [(SNat.p 1, 3, 3, 10)],
  [(SNat.p 1, 3, 1, 12), (SNat.p 1, 1, 3, 12)],
  [(SNat.p 1, 1, 1, 14)]
]

def B_T1g_0 : List (List BasisTerm) :=
[
  [(SNat.p 1, 0, 3, 1), (SNat.m 1, 0, 1, 3)],
  [(SNat.p 1, 0, 5, 1), (SNat.m 1, 0, 1, 5)],
  [(SNat.p 1, 2, 3, 1), (SNat.m 1, 2, 1, 3)],
  [(SNat.p 1, 0, 7, 1), (SNat.m 1, 0, 1, 7)],
  [(SNat.p 1, 0, 5, 3), (SNat.m 1, 0, 3, 5)],
  [(SNat.p 1, 2, 5, 1), (SNat.m 1, 2, 1, 5)],
  [(SNat.p 1, 4, 3, 1), (SNat.m 1, 4, 1, 3)],
  [(SNat.p 1, 0, 9, 1), (SNat.m 1, 0, 1, 9)],
  [(SNat.p 1, 0, 7, 3), (SNat.m 1, 0, 3, 7)],
  [(SNat.p 1, 2, 7, 1), (SNat.m 1, 2, 1, 7)],
  [(SNat.p 1, 2, 5, 3), (SNat.m 1, 2, 3, 5)],
  [(SNat.p 1, 4, 5, 1), (SNat.m 1, 4, 1, 5)],
  [(SNat.p 1, 6, 3, 1), (SNat.m 1, 6, 1, 3)],
  [(SNat.p 1, 0, 11, 1), (SNat.m 1, 0, 1, 11)],
  [(SNat.p 1, 0, 9, 3), (SNat.m 1, 0, 3, 9)],
  [(SNat.p 1, 0, 7, 5), (SNat.m 1, 0, 5, 7)],
  [(SNat.p 1, 2, 9, 1), (SNat.m 1, 2, 1, 9)],
  [(SNat.p 1, 2, 7, 3), (SNat.m 1, 2, 3, 7)],
  [(SNat.p 1, 4, 7, 1), (SNat.m 1, 4, 1, 7)],
  [(SNat.p 1, 4, 5, 3), (SNat.m 1, 4, 3, 5)],
  [(SNat.p 1, 6, 5, 1), (SNat.m 1, 6, 1, 5)],
  [(SNat.p 1, 8, 3, 1), (SNat.m 1, 8, 1, 3)],
  [(SNat.p 1, 0, 13, 1), (SNat.m 1, 0, 1, 13)],
  [(SNat.p 1, 0, 11, 3), (SNat.m 1, 0, 3, 11)],
  [(SNat.p 1, 0, 9, 5), (SNat.m 1, 0, 5, 9)],
  [(SNat.p 1, 2, 11, 1), (SNat.m 1, 2, 1, 11)],
  [(SNat.p 1, 2, 9, 3), (SNat.m 1, 2, 3, 9)],
  [(SNat.p 1, 2, 7, 5), (SNat.m 1, 2, 5, 7)],
  [(SNat.p 1, 4, 9, 1), (SNat.m 1, 4, 1, 9)],
  [(SNat.p 1, 4, 7, 3), (SNat.m 1, 4, 3, 7)],
  [(SNat.p 1, 6, 7, 1), (SNat.m 1, 6, 1, 7)],
  [(SNat.p 1, 6, 5, 3), (SNat.m 1, 6, 3, 5)],
  [(SNat.p 1, 8, 5, 1), (SNat.m 1, 8, 1, 5)],
  [(SNat.p 1, 10, 3, 1), (SNat.m 1, 10, 1, 3)],
  [(SNat.p 1, 0, 15, 1), (SNat.m 1, 0, 1, 15)],
  [(SNat.p 1, 0, 13, 3), (SNat.m 1, 0, 3, 13)],
  [(SNat.p 1, 0, 11, 5), (SNat.m 1, 0, 5, 11)],
  [(SNat.p 1, 0, 9, 7), (SNat.m 1, 0, 7, 9)],
  [(SNat.p 1, 2, 13, 1), (SNat.m 1, 2, 1, 13)],
  [(SNat.p 1, 2, 11, 3), (SNat.m 1, 2, 3, 11)],
  [(SNat.p 1, 2, 9, 5), (SNat.m 1, 2, 5, 9)],
  [(SNat.p 1, 4, 11, 1), (SNat.m 1, 4, 1, 11)],
  [(SNat.p 1, 4, 9, 3), (SNat.m 1, 4, 3, 9)],
  [(SNat.p 1, 4, 7, 5), (SNat.m 1, 4, 5, 7)],
  [(SNat.p 1, 6, 9, 1), (SNat.m 1, 6, 1, 9)],
  [(SNat.p 1, 6, 7, 3), (SNat.m 1, 6, 3, 7)],
  [(SNat.p 1, 8, 7, 1), (SNat.m 1, 8, 1, 7)],
  [(SNat.p 1, 8, 5, 3), (SNat.m 1, 8, 3, 5)],
  [(SNat.p 1, 10, 5, 1), (SNat.m 1, 10, 1, 5)],
  [(SNat.p 1, 12, 3, 1), (SNat.m 1, 12, 1, 3)]
]

def B_T1g_1 : List (List BasisTerm) :=
[
  [(SNat.p 1, 1, 0, 3), (SNat.m 1, 3, 0, 1)],
  [(SNat.p 1, 1, 0, 5), (SNat.m 1, 5, 0, 1)],
  [(SNat.p 1, 1, 2, 3), (SNat.m 1, 3, 2, 1)],
  [(SNat.p 1, 1, 0, 7), (SNat.m 1, 7, 0, 1)],
  [(SNat.p 1, 3, 0, 5), (SNat.m 1, 5, 0, 3)],
  [(SNat.p 1, 1, 2, 5), (SNat.m 1, 5, 2, 1)],
  [(SNat.p 1, 1, 4, 3), (SNat.m 1, 3, 4, 1)],
  [(SNat.p 1, 1, 0, 9), (SNat.m 1, 9, 0, 1)],
  [(SNat.p 1, 3, 0, 7), (SNat.m 1, 7, 0, 3)],
  [(SNat.p 1, 1, 2, 7), (SNat.m 1, 7, 2, 1)],
  [(SNat.p 1, 3, 2, 5), (SNat.m 1, 5, 2, 3)],
  [(SNat.p 1, 1, 4, 5), (SNat.m 1, 5, 4, 1)],
  [(SNat.p 1, 1, 6, 3), (SNat.m 1, 3, 6, 1)],
  [(SNat.p 1, 1, 0, 11), (SNat.m 1, 11, 0, 1)],
  [(SNat.p 1, 3, 0, 9), (SNat.m 1, 9, 0, 3)],
  [(SNat.p 1, 5, 0, 7), (SNat.m 1, 7, 0, 5)],
  [(SNat.p 1, 1, 2, 9), (SNat.m 1, 9, 2, 1)],
  [(SNat.p 1, 3, 2, 7), (SNat.m 1, 7, 2, 3)],
  [(SNat.p 1, 1, 4, 7), (SNat.m 1, 7, 4, 1)],
  [(SNat.p 1, 3, 4, 5), (SNat.m 1, 5, 4, 3)],
  [(SNat.p 1, 1, 6, 5), (SNat.m 1, 5, 6, 1)],
  [(SNat.p 1, 1, 8, 3), (SNat.m 1, 3, 8, 1)],
  [(SNat.p 1, 1, 0, 13), (SNat.m 1, 13, 0, 1)],
  [(SNat.p 1, 3, 0, 11), (SNat.m 1, 11, 0, 3)],
  [(SNat.p 1, 5, 0, 9), (SNat.m 1, 9, 0, 5)],
  [(SNat.p 1, 1, 2, 11), (SNat.m 1, 11, 2, 1)],
  [(SNat.p 1, 3, 2, 9), (SNat.m 1, 9, 2, 3)],
  [(SNat.p 1, 5, 2, 7), (SNat.m 1, 7, 2, 5)],
  [(SNat.p 1, 1, 4, 9), (SNat.m 1, 9, 4, 1)],
  [(SNat.p 1, 3, 4, 7), (SNat.m 1, 7, 4, 3)],
  [(SNat.p 1, 1, 6, 7), (SNat.m 1, 7, 6, 1)],
  [(SNat.p 1, 3, 6, 5), (SNat.m 1, 5, 6, 3)],
  [(SNat.p 1, 1, 8, 5), (SNat.m 1, 5, 8, 1)],
  [(SNat.p 1, 1, 10, 3), (SNat.m 1, 3, 10, 1)],
  [(SNat.p 1, 1, 0, 15), (SNat.m 1, 15, 0, 1)],
  [(SNat.p 1, 3, 0, 13), (SNat.m 1, 13, 0, 3)],
  [(SNat.p 1, 5, 0, 11), (SNat.m 1, 11, 0, 5)],
  [(SNat.p 1, 7, 0, 9), (SNat.m 1, 9, 0, 7)],
  [(SNat.p 1, 1, 2, 13), (SNat.m 1, 13, 2, 1)],
  [(SNat.p 1, 3, 2, 11), (SNat.m 1, 11, 2, 3)],
  [(SNat.p 1, 5, 2, 9), (SNat.m 1, 9, 2, 5)],
  [(SNat.p 1, 1, 4, 11), (SNat.m 1, 11, 4, 1)],
  [(SNat.p 1, 3, 4, 9), (SNat.m 1, 9, 4, 3)],
  [(SNat.p 1, 5, 4, 7), (SNat.m 1, 7, 4, 5)],
  [(SNat.p 1, 1, 6, 9), (SNat.m 1, 9, 6, 1)],
  [(SNat.p 1, 3, 6, 7), (SNat.m 1, 7, 6, 3)],
  [(SNat.p 1, 1, 8, 7), (SNat.m 1, 7, 8, 1)],
  [(SNat.p 1, 3, 8, 5), (SNat.m 1, 5, 8, 3)],
  [(SNat.p 1, 1, 10, 5), (SNat.m 1, 5, 10, 1)],
  [(SNat.p 1, 1, 12, 3), (SNat.m 1, 3, 12, 1)]
]

def B_T1g_2 : List (List BasisTerm) :=
[
  [(SNat.p 1, 3, 1, 0), (SNat.m 1, 1, 3, 0)],
  [(SNat.p 1, 5, 1, 0), (SNat.m 1, 1, 5, 0)],
  [(SNat.p 1, 3, 1, 2), (SNat.m 1, 1, 3, 2)],
  [(SNat.p 1, 7, 1, 0), (SNat.m 1, 1, 7, 0)],
  [(SNat.p 1, 5, 3, 0), (SNat.m 1, 3, 5, 0)],
  [(SNat.p 1, 5, 1, 2), (SNat.m 1, 1, 5, 2)],
  [(SNat.p 1, 3, 1, 4), (SNat.m 1, 1, 3, 4)],
  [(SNat.p 1, 9, 1, 0), (SNat.m 1, 1, 9, 0)],
  [(SNat.p 1, 7, 3, 0), (SNat.m 1, 3, 7, 0)],
  [(SNat.p 1, 7, 1, 2), (SNat.m 1, 1, 7, 2)],
  [(SNat.p 1, 5, 3, 2), (SNat.m 1, 3, 5, 2)],
  [(SNat.p 1, 5, 1, 4), (SNat.m 1, 1, 5, 4)],
  [(SNat.p 1, 3, 1, 6), (SNat.m 1, 1, 3, 6)],
  [(SNat.p 1, 11, 1, 0), (SNat.m 1, 1, 11, 0)],
  [(SNat.p 1, 9, 3, 0), (SNat.m 1, 3, 9, 0)],
  [(SNat.p 1, 7, 5, 0), (SNat.m 1, 5, 7, 0)],
  [(SNat.p 1, 9, 1, 2), (SNat.m 1, 1, 9, 2)],
  [(SNat.p 1, 7, 3, 2), (SNat.m 1, 3, 7, 2)],
  [(SNat.p 1, 7, 1, 4), (SNat.m 1, 1, 7, 4)],
  [(SNat.p 1, 5, 3, 4), (SNat.m 1, 3, 5, 4)],
  [(SNat.p 1, 5, 1, 6), (SNat.m 1, 1, 5, 6)],
  [(SNat.p 1, 3, 1, 8), (SNat.m 1, 1, 3, 8)],
  [(SNat.p 1, 13, 1, 0), (SNat.m 1, 1, 13, 0)],
  [(SNat.p 1, 11, 3, 0), (SNat.m 1, 3, 11, 0)],
  [(SNat.p 1, 9, 5, 0), (SNat.m 1, 5, 9, 0)],
  [(SNat.p 1, 11, 1, 2), (SNat.m 1, 1, 11, 2)],
  [(SNat.p 1, 9, 3, 2), (SNat.m 1, 3, 9, 2)],
  [(SNat.p 1, 7, 5, 2), (SNat.m 1, 5, 7, 2)],
  [(SNat.p 1, 9, 1, 4), (SNat.m 1, 1, 9, 4)],
  [(SNat.p 1, 7, 3, 4), (SNat.m 1, 3, 7, 4)],
  [(SNat.p 1, 7, 1, 6), (SNat.m 1, 1, 7, 6)],
  [(SNat.p 1, 5, 3, 6), (SNat.m 1, 3, 5, 6)],
  [(SNat.p 1, 5, 1, 8), (SNat.m 1, 1, 5, 8)],
  [(SNat.p 1, 3, 1, 10), (SNat.m 1, 1, 3, 10)],
  [(SNat.p 1, 15, 1, 0), (SNat.m 1, 1, 15, 0)],
  [(SNat.p 1, 13, 3, 0), (SNat.m 1, 3, 13, 0)],
  [(SNat.p 1, 11, 5, 0), (SNat.m 1, 5, 11, 0)],
  [(SNat.p 1, 9, 7, 0), (SNat.m 1, 7, 9, 0)],
  [(SNat.p 1, 13, 1, 2), (SNat.m 1, 1, 13, 2)],
  [(SNat.p 1, 11, 3, 2), (SNat.m 1, 3, 11, 2)],
  [(SNat.p 1, 9, 5, 2), (SNat.m 1, 5, 9, 2)],
  [(SNat.p 1, 11, 1, 4), (SNat.m 1, 1, 11, 4)],
  [(SNat.p 1, 9, 3, 4), (SNat.m 1, 3, 9, 4)],
  [(SNat.p 1, 7, 5, 4), (SNat.m 1, 5, 7, 4)],
  [(SNat.p 1, 9, 1, 6), (SNat.m 1, 1, 9, 6)],
  [(SNat.p 1, 7, 3, 6), (SNat.m 1, 3, 7, 6)],
  [(SNat.p 1, 7, 1, 8), (SNat.m 1, 1, 7, 8)],
  [(SNat.p 1, 5, 3, 8), (SNat.m 1, 3, 5, 8)],
  [(SNat.p 1, 5, 1, 10), (SNat.m 1, 1, 5, 10)],
  [(SNat.p 1, 3, 1, 12), (SNat.m 1, 1, 3, 12)]
]

private theorem pd_A1g_0 : checkBasisParDeg 0 0 0 41 B_A1g_0 = true := by decide +kernel
private theorem pd_A2g_0 : checkBasisParDeg 0 0 0 16 B_A2g_0 = true := by decide +kernel
private theorem pd_Eg_0 : checkBasisParDeg 0 0 0 54 B_Eg_0 = true := by decide +kernel
private theorem pd_Eg_1 : checkBasisParDeg 0 0 0 54 B_Eg_1 = true := by decide +kernel
private theorem pd_A2u_0 : checkBasisParDeg 1 1 1 31 B_A2u_0 = true := by decide +kernel
private theorem pd_A1u_0 : checkBasisParDeg 1 1 1 11 B_A1u_0 = true := by decide +kernel
private theorem pd_Eu_0 : checkBasisParDeg 1 1 1 39 B_Eu_0 = true := by decide +kernel
private theorem pd_Eu_1 : checkBasisParDeg 1 1 1 39 B_Eu_1 = true := by decide +kernel
private theorem pd_T1u_0 : checkBasisParDeg 1 0 0 95 B_T1u_0 = true := by decide +kernel
private theorem pd_T1u_1 : checkBasisParDeg 0 1 0 95 B_T1u_1 = true := by decide +kernel
private theorem pd_T1u_2 : checkBasisParDeg 0 0 1 95 B_T1u_2 = true := by decide +kernel
private theorem pd_T2u_0 : checkBasisParDeg 1 0 0 70 B_T2u_0 = true := by decide +kernel
private theorem pd_T2u_1 : checkBasisParDeg 0 1 0 70 B_T2u_1 = true := by decide +kernel
private theorem pd_T2u_2 : checkBasisParDeg 0 0 1 70 B_T2u_2 = true := by decide +kernel
private theorem pd_T2g_0 : checkBasisParDeg 0 1 1 70 B_T2g_0 = true := by decide +kernel
private theorem pd_T2g_1 : checkBasisParDeg 1 0 1 70 B_T2g_1 = true := by decide +kernel
private theorem pd_T2g_2 : checkBasisParDeg 1 1 0 70 B_T2g_2 = true := by decide +kernel
private theorem pd_T1g_0 : checkBasisParDeg 0 1 1 50 B_T1g_0 = true := by decide +kernel
private theorem pd_T1g_1 : checkBasisParDeg 1 0 1 50 B_T1g_1 = true := by decide +kernel
private theorem pd_T1g_2 : checkBasisParDeg 1 1 0 50 B_T1g_2 = true := by decide +kernel

private theorem sym_A1g : check1DSymm (SNat.p 1) B_A1g_0 = true := by decide +kernel
private theorem sym_A2g : check1DSymm (SNat.m 1) B_A2g_0 = true := by decide +kernel
private theorem sym_Eg : check2DSymm B_Eg_0 B_Eg_1 = true := by decide +kernel
private theorem sym_A2u : check1DSymm (SNat.p 1) B_A2u_0 = true := by decide +kernel
private theorem sym_A1u : check1DSymm (SNat.m 1) B_A1u_0 = true := by decide +kernel
private theorem sym_Eu : check2DSymm B_Eu_0 B_Eu_1 = true := by decide +kernel
private theorem sym_T1u : check3DSymm (SNat.p 1) B_T1u_0 B_T1u_1 B_T1u_2 = true := by decide +kernel
private theorem sym_T2u : check3DSymm (SNat.m 1) B_T2u_0 B_T2u_1 B_T2u_2 = true := by decide +kernel
private theorem sym_T2g : check3DSymm (SNat.p 1) B_T2g_0 B_T2g_1 B_T2g_2 = true := by decide +kernel
private theorem sym_T1g : check3DSymm (SNat.m 1) B_T1g_0 B_T1g_1 B_T1g_2 = true := by decide +kernel

noncomputable def evalGramScaled (w0 w1 w2 : ℝ) : ℝ :=
  6 * (
    evalQuadScaled 41 W_A1g B_A1g_0 w0 w1 w2 +
    evalQuadScaled 16 W_A2g B_A2g_0 w0 w1 w2 +
    (3 * evalQuadScaled 54 W_Eg B_Eg_0 w0 w1 w2 + evalQuadScaled 54 W_Eg B_Eg_1 w0 w1 w2) +
    evalQuadScaled 31 W_A2u B_A2u_0 w0 w1 w2 +
    evalQuadScaled 11 W_A1u B_A1u_0 w0 w1 w2 +
    (3 * evalQuadScaled 39 W_Eu B_Eu_0 w0 w1 w2 + evalQuadScaled 39 W_Eu B_Eu_1 w0 w1 w2) +
    (evalQuadScaled 95 W_T1u B_T1u_0 w0 w1 w2 + evalQuadScaled 95 W_T1u B_T1u_1 w0 w1 w2 + evalQuadScaled 95 W_T1u B_T1u_2 w0 w1 w2) +
    (evalQuadScaled 70 W_T2u B_T2u_0 w0 w1 w2 + evalQuadScaled 70 W_T2u B_T2u_1 w0 w1 w2 + evalQuadScaled 70 W_T2u B_T2u_2 w0 w1 w2) +
    (evalQuadScaled 70 W_T2g B_T2g_0 w0 w1 w2 + evalQuadScaled 70 W_T2g B_T2g_1 w0 w1 w2 + evalQuadScaled 70 W_T2g B_T2g_2 w0 w1 w2) +
    (evalQuadScaled 50 W_T1g B_T1g_0 w0 w1 w2 + evalQuadScaled 50 W_T1g B_T1g_1 w0 w1 w2 + evalQuadScaled 50 W_T1g B_T1g_2 w0 w1 w2)
  )

theorem evalGramScaled_nonneg (w0 w1 w2 : ℝ) : 0 ≤ evalGramScaled w0 w1 w2 := by
  unfold evalGramScaled evalQuadScaled
  have h1 := psd_A1g (fun i => evalBasisScaled (B_A1g_0.getD i.val []) w0 w1 w2)
  have h2 := psd_A2g (fun i => evalBasisScaled (B_A2g_0.getD i.val []) w0 w1 w2)
  have h3a := psd_Eg (fun i => evalBasisScaled (B_Eg_0.getD i.val []) w0 w1 w2)
  have h3b := psd_Eg (fun i => evalBasisScaled (B_Eg_1.getD i.val []) w0 w1 w2)
  have h4 := psd_A2u (fun i => evalBasisScaled (B_A2u_0.getD i.val []) w0 w1 w2)
  have h5 := psd_A1u (fun i => evalBasisScaled (B_A1u_0.getD i.val []) w0 w1 w2)
  have h6a := psd_Eu (fun i => evalBasisScaled (B_Eu_0.getD i.val []) w0 w1 w2)
  have h6b := psd_Eu (fun i => evalBasisScaled (B_Eu_1.getD i.val []) w0 w1 w2)
  have h7a := psd_T1u (fun i => evalBasisScaled (B_T1u_0.getD i.val []) w0 w1 w2)
  have h7b := psd_T1u (fun i => evalBasisScaled (B_T1u_1.getD i.val []) w0 w1 w2)
  have h7c := psd_T1u (fun i => evalBasisScaled (B_T1u_2.getD i.val []) w0 w1 w2)
  have h8a := psd_T2u (fun i => evalBasisScaled (B_T2u_0.getD i.val []) w0 w1 w2)
  have h8b := psd_T2u (fun i => evalBasisScaled (B_T2u_1.getD i.val []) w0 w1 w2)
  have h8c := psd_T2u (fun i => evalBasisScaled (B_T2u_2.getD i.val []) w0 w1 w2)
  have h9a := psd_T2g (fun i => evalBasisScaled (B_T2g_0.getD i.val []) w0 w1 w2)
  have h9b := psd_T2g (fun i => evalBasisScaled (B_T2g_1.getD i.val []) w0 w1 w2)
  have h9c := psd_T2g (fun i => evalBasisScaled (B_T2g_2.getD i.val []) w0 w1 w2)
  have h10a := psd_T1g (fun i => evalBasisScaled (B_T1g_0.getD i.val []) w0 w1 w2)
  have h10b := psd_T1g (fun i => evalBasisScaled (B_T1g_1.getD i.val []) w0 w1 w2)
  have h10c := psd_T1g (fun i => evalBasisScaled (B_T1g_2.getD i.val []) w0 w1 w2)
  linarith

theorem evalGramScaled_evenPoly3 : IsEvenPoly3 17 evalGramScaled := by
  have h1 := evalQuadScaled_evenPoly3 0 0 0 41 W_A1g B_A1g_0 pd_A1g_0
  have h2 := evalQuadScaled_evenPoly3 0 0 0 16 W_A2g B_A2g_0 pd_A2g_0
  have h3a := (evalQuadScaled_evenPoly3 0 0 0 54 W_Eg B_Eg_0 pd_Eg_0).smul 3
  have h3b := evalQuadScaled_evenPoly3 0 0 0 54 W_Eg B_Eg_1 pd_Eg_1
  have h4 := evalQuadScaled_evenPoly3 1 1 1 31 W_A2u B_A2u_0 pd_A2u_0
  have h5 := evalQuadScaled_evenPoly3 1 1 1 11 W_A1u B_A1u_0 pd_A1u_0
  have h6a := (evalQuadScaled_evenPoly3 1 1 1 39 W_Eu B_Eu_0 pd_Eu_0).smul 3
  have h6b := evalQuadScaled_evenPoly3 1 1 1 39 W_Eu B_Eu_1 pd_Eu_1
  have h7 := ((evalQuadScaled_evenPoly3 1 0 0 95 W_T1u B_T1u_0 pd_T1u_0).add (evalQuadScaled_evenPoly3 0 1 0 95 W_T1u B_T1u_1 pd_T1u_1)).add (evalQuadScaled_evenPoly3 0 0 1 95 W_T1u B_T1u_2 pd_T1u_2)
  have h8 := ((evalQuadScaled_evenPoly3 1 0 0 70 W_T2u B_T2u_0 pd_T2u_0).add (evalQuadScaled_evenPoly3 0 1 0 70 W_T2u B_T2u_1 pd_T2u_1)).add (evalQuadScaled_evenPoly3 0 0 1 70 W_T2u B_T2u_2 pd_T2u_2)
  have h9 := ((evalQuadScaled_evenPoly3 0 1 1 70 W_T2g B_T2g_0 pd_T2g_0).add (evalQuadScaled_evenPoly3 1 0 1 70 W_T2g B_T2g_1 pd_T2g_1)).add (evalQuadScaled_evenPoly3 1 1 0 70 W_T2g B_T2g_2 pd_T2g_2)
  have h10 := ((evalQuadScaled_evenPoly3 0 1 1 50 W_T1g B_T1g_0 pd_T1g_0).add (evalQuadScaled_evenPoly3 1 0 1 50 W_T1g B_T1g_1 pd_T1g_1)).add (evalQuadScaled_evenPoly3 1 1 0 50 W_T1g B_T1g_2 pd_T1g_2)
  exact (((((((((h1.add h2).add (h3a.add h3b)).add h4).add h5).add (h6a.add h6b)).add h7).add h8).add h9).add h10).smul 6

theorem evalGramScaled_swap01 (x y z : ℝ) : evalGramScaled y x z = evalGramScaled x y z := by
  have hp1 : (SNat.p 1).toReal * (SNat.p 1).toReal = 1 := by simp [SNat.toReal]
  have hm1 : (SNat.m 1).toReal * (SNat.m 1).toReal = 1 := by simp [SNat.toReal]
  have h1 := (check1DSymm_sound (SNat.p 1) hp1 W_A1g B_A1g_0 pd_A1g_0 sym_A1g).1 x y z
  have h2 := (check1DSymm_sound (SNat.m 1) hm1 W_A2g B_A2g_0 pd_A2g_0 sym_A2g).1 x y z
  have h3 := (check2DSymm_sound W_Eg B_Eg_0 B_Eg_1 pd_Eg_0 pd_Eg_1 sym_Eg).1 x y z
  have h4 := (check1DSymm_sound (SNat.p 1) hp1 W_A2u B_A2u_0 pd_A2u_0 sym_A2u).1 x y z
  have h5 := (check1DSymm_sound (SNat.m 1) hm1 W_A1u B_A1u_0 pd_A1u_0 sym_A1u).1 x y z
  have h6 := (check2DSymm_sound W_Eu B_Eu_0 B_Eu_1 pd_Eu_0 pd_Eu_1 sym_Eu).1 x y z
  have h7 := (check3DSymm_sound (SNat.p 1) hp1 W_T1u B_T1u_0 B_T1u_1 B_T1u_2 pd_T1u_0 pd_T1u_1 pd_T1u_2 sym_T1u).1 x y z
  have h8 := (check3DSymm_sound (SNat.m 1) hm1 W_T2u B_T2u_0 B_T2u_1 B_T2u_2 pd_T2u_0 pd_T2u_1 pd_T2u_2 sym_T2u).1 x y z
  have h9 := (check3DSymm_sound (SNat.p 1) hp1 W_T2g B_T2g_0 B_T2g_1 B_T2g_2 pd_T2g_0 pd_T2g_1 pd_T2g_2 sym_T2g).1 x y z
  have h10 := (check3DSymm_sound (SNat.m 1) hm1 W_T1g B_T1g_0 B_T1g_1 B_T1g_2 pd_T1g_0 pd_T1g_1 pd_T1g_2 sym_T1g).1 x y z
  unfold evalGramScaled; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem evalGramScaled_swap12 (x y z : ℝ) : evalGramScaled x z y = evalGramScaled x y z := by
  have hp1 : (SNat.p 1).toReal * (SNat.p 1).toReal = 1 := by simp [SNat.toReal]
  have hm1 : (SNat.m 1).toReal * (SNat.m 1).toReal = 1 := by simp [SNat.toReal]
  have h1 := (check1DSymm_sound (SNat.p 1) hp1 W_A1g B_A1g_0 pd_A1g_0 sym_A1g).2 x y z
  have h2 := (check1DSymm_sound (SNat.m 1) hm1 W_A2g B_A2g_0 pd_A2g_0 sym_A2g).2 x y z
  have h3 := (check2DSymm_sound W_Eg B_Eg_0 B_Eg_1 pd_Eg_0 pd_Eg_1 sym_Eg).2 x y z
  have h4 := (check1DSymm_sound (SNat.p 1) hp1 W_A2u B_A2u_0 pd_A2u_0 sym_A2u).2 x y z
  have h5 := (check1DSymm_sound (SNat.m 1) hm1 W_A1u B_A1u_0 pd_A1u_0 sym_A1u).2 x y z
  have h6 := (check2DSymm_sound W_Eu B_Eu_0 B_Eu_1 pd_Eu_0 pd_Eu_1 sym_Eu).2 x y z
  have h7 := (check3DSymm_sound (SNat.p 1) hp1 W_T1u B_T1u_0 B_T1u_1 B_T1u_2 pd_T1u_0 pd_T1u_1 pd_T1u_2 sym_T1u).2 x y z
  have h8 := (check3DSymm_sound (SNat.m 1) hm1 W_T2u B_T2u_0 B_T2u_1 B_T2u_2 pd_T2u_0 pd_T2u_1 pd_T2u_2 sym_T2u).2 x y z
  have h9 := (check3DSymm_sound (SNat.p 1) hp1 W_T2g B_T2g_0 B_T2g_1 B_T2g_2 pd_T2g_0 pd_T2g_1 pd_T2g_2 sym_T2g).2 x y z
  have h10 := (check3DSymm_sound (SNat.m 1) hm1 W_T1g B_T1g_0 B_T1g_1 B_T1g_2 pd_T1g_0 pd_T1g_1 pd_T1g_2 sym_T1g).2 x y z
  unfold evalGramScaled; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

def evalQuadBlockInt (W : List (List SNat)) (basis : List (List BasisTerm)) (h0 h1 h2 : List SNat) : SNat :=
  quadSNatUpper W (basis.map fun row => evalBasisInt h0 h1 h2 row (SNat.p 0))

lemma evalQuadBlockInt_toReal (p0 p1 p2 n x0 x1 x2 : Nat)
    (W R : List (List SNat)) (basis : List (List BasisTerm))
    (hmeta : checkMatMeta n W R = true)
    (hpd : checkBasisParDeg p0 p1 p2 n basis = true) :
    (evalQuadBlockInt W basis (hermTable18 x0) (hermTable18 x1) (hermTable18 x2)).toReal =
      evalQuadScaled n W basis (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
  have hm := checkMatMeta_sound n W R hmeta
  have hblen : basis.length = n := by
    simp only [checkBasisParDeg, Bool.and_eq_true, Nat.beq_eq] at hpd; exact hpd.1
  set v := basis.map fun row => evalBasisInt (hermTable18 x0) (hermTable18 x1) (hermTable18 x2) row (SNat.p 0)
  have hvlen : v.length = n := by simp [v, hblen]
  rw [evalQuadBlockInt, quadSNatUpper_toReal W v n hm.1 hvlen hm.2.2.1 hm.2.2.2.2]
  unfold evalQuadScaled
  have hv_eq : ∀ i : Fin n, getSNatR v i.val = evalBasisScaled (basis.getD i.val []) (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
    intro i
    have hi : i.val < basis.length := by rw [hblen]; exact i.isLt
    have hbd : ∀ t ∈ basis.getD i.val [], t.2.1 ≤ 17 ∧ t.2.2.1 ≤ 17 ∧ t.2.2.2 ≤ 17 := by
      intro t ht; have h18 := basisRow_lt18 hpd i t ht; omega
    have hget : getSNatR v i.val =
        (evalBasisInt (hermTable18 x0) (hermTable18 x1) (hermTable18 x2) (basis.getD i.val []) (SNat.p 0)).toReal := by
      simp only [v, getSNatR, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
      congr 2; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hget, evalBasisInt_toReal x0 x1 x2 _ (SNat.p 0) hbd]; simp [SNat.toReal]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hv_eq i, hv_eq j]

noncomputable def evalGramScaledInt (x0 x1 x2 : Nat) : SNat :=
  let h0 := hermTable18 x0; let h1 := hermTable18 x1; let h2 := hermTable18 x2
  let q1 := evalQuadBlockInt W_A1g B_A1g_0 h0 h1 h2
  let q2 := evalQuadBlockInt W_A2g B_A2g_0 h0 h1 h2
  let q3 := snatAdd (snatScaleN 3 (evalQuadBlockInt W_Eg B_Eg_0 h0 h1 h2)) (evalQuadBlockInt W_Eg B_Eg_1 h0 h1 h2)
  let q4 := evalQuadBlockInt W_A2u B_A2u_0 h0 h1 h2
  let q5 := evalQuadBlockInt W_A1u B_A1u_0 h0 h1 h2
  let q6 := snatAdd (snatScaleN 3 (evalQuadBlockInt W_Eu B_Eu_0 h0 h1 h2)) (evalQuadBlockInt W_Eu B_Eu_1 h0 h1 h2)
  let q7 := snatAdd (snatAdd (evalQuadBlockInt W_T1u B_T1u_0 h0 h1 h2) (evalQuadBlockInt W_T1u B_T1u_1 h0 h1 h2)) (evalQuadBlockInt W_T1u B_T1u_2 h0 h1 h2)
  let q8 := snatAdd (snatAdd (evalQuadBlockInt W_T2u B_T2u_0 h0 h1 h2) (evalQuadBlockInt W_T2u B_T2u_1 h0 h1 h2)) (evalQuadBlockInt W_T2u B_T2u_2 h0 h1 h2)
  let q9 := snatAdd (snatAdd (evalQuadBlockInt W_T2g B_T2g_0 h0 h1 h2) (evalQuadBlockInt W_T2g B_T2g_1 h0 h1 h2)) (evalQuadBlockInt W_T2g B_T2g_2 h0 h1 h2)
  let q10 := snatAdd (snatAdd (evalQuadBlockInt W_T1g B_T1g_0 h0 h1 h2) (evalQuadBlockInt W_T1g B_T1g_1 h0 h1 h2)) (evalQuadBlockInt W_T1g B_T1g_2 h0 h1 h2)
  snatScaleN 6 (snatAdd (snatAdd (snatAdd (snatAdd (snatAdd (snatAdd (snatAdd (snatAdd (snatAdd q1 q2) q3) q4) q5) q6) q7) q8) q9) q10)

theorem evalGramScaledInt_toReal (x0 x1 x2 : Nat) :
    (evalGramScaledInt x0 x1 x2).toReal = evalGramScaled (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
  unfold evalGramScaledInt evalGramScaled
  simp only [snatScaleN_toReal, snatAdd_toReal, Nat.cast_ofNat]
  rw [evalQuadBlockInt_toReal 0 0 0 41 x0 x1 x2 W_A1g R_A1g B_A1g_0 meta_A1g pd_A1g_0,
      evalQuadBlockInt_toReal 0 0 0 16 x0 x1 x2 W_A2g R_A2g B_A2g_0 meta_A2g pd_A2g_0,
      evalQuadBlockInt_toReal 0 0 0 54 x0 x1 x2 W_Eg R_Eg B_Eg_0 meta_Eg pd_Eg_0,
      evalQuadBlockInt_toReal 0 0 0 54 x0 x1 x2 W_Eg R_Eg B_Eg_1 meta_Eg pd_Eg_1,
      evalQuadBlockInt_toReal 1 1 1 31 x0 x1 x2 W_A2u R_A2u B_A2u_0 meta_A2u pd_A2u_0,
      evalQuadBlockInt_toReal 1 1 1 11 x0 x1 x2 W_A1u R_A1u B_A1u_0 meta_A1u pd_A1u_0,
      evalQuadBlockInt_toReal 1 1 1 39 x0 x1 x2 W_Eu R_Eu B_Eu_0 meta_Eu pd_Eu_0,
      evalQuadBlockInt_toReal 1 1 1 39 x0 x1 x2 W_Eu R_Eu B_Eu_1 meta_Eu pd_Eu_1,
      evalQuadBlockInt_toReal 1 0 0 95 x0 x1 x2 W_T1u R_T1u B_T1u_0 meta_T1u pd_T1u_0,
      evalQuadBlockInt_toReal 0 1 0 95 x0 x1 x2 W_T1u R_T1u B_T1u_1 meta_T1u pd_T1u_1,
      evalQuadBlockInt_toReal 0 0 1 95 x0 x1 x2 W_T1u R_T1u B_T1u_2 meta_T1u pd_T1u_2,
      evalQuadBlockInt_toReal 1 0 0 70 x0 x1 x2 W_T2u R_T2u B_T2u_0 meta_T2u pd_T2u_0,
      evalQuadBlockInt_toReal 0 1 0 70 x0 x1 x2 W_T2u R_T2u B_T2u_1 meta_T2u pd_T2u_1,
      evalQuadBlockInt_toReal 0 0 1 70 x0 x1 x2 W_T2u R_T2u B_T2u_2 meta_T2u pd_T2u_2,
      evalQuadBlockInt_toReal 0 1 1 70 x0 x1 x2 W_T2g R_T2g B_T2g_0 meta_T2g pd_T2g_0,
      evalQuadBlockInt_toReal 1 0 1 70 x0 x1 x2 W_T2g R_T2g B_T2g_1 meta_T2g pd_T2g_1,
      evalQuadBlockInt_toReal 1 1 0 70 x0 x1 x2 W_T2g R_T2g B_T2g_2 meta_T2g pd_T2g_2,
      evalQuadBlockInt_toReal 0 1 1 50 x0 x1 x2 W_T1g R_T1g B_T1g_0 meta_T1g pd_T1g_0,
      evalQuadBlockInt_toReal 1 0 1 50 x0 x1 x2 W_T1g R_T1g B_T1g_1 meta_T1g pd_T1g_1,
      evalQuadBlockInt_toReal 1 1 0 50 x0 x1 x2 W_T1g R_T1g B_T1g_2 meta_T1g pd_T1g_2]

def GRAM_L1_BOUND : Nat := 217602120502026958287865916725282193726668093344497156204795537176345824223620844486946831809750499328

noncomputable def gramL1Expr : Nat :=
  6 * (
    (41 * 41 * matAbsSum W_A1g * (maxRowL1 B_A1g_0 * maxRowL1 B_A1g_0)) +
    (16 * 16 * matAbsSum W_A2g * (maxRowL1 B_A2g_0 * maxRowL1 B_A2g_0)) +
    (3 * (54 * 54 * matAbsSum W_Eg * (maxRowL1 B_Eg_0 * maxRowL1 B_Eg_0)) +
      (54 * 54 * matAbsSum W_Eg * (maxRowL1 B_Eg_1 * maxRowL1 B_Eg_1))) +
    (31 * 31 * matAbsSum W_A2u * (maxRowL1 B_A2u_0 * maxRowL1 B_A2u_0)) +
    (11 * 11 * matAbsSum W_A1u * (maxRowL1 B_A1u_0 * maxRowL1 B_A1u_0)) +
    (3 * (39 * 39 * matAbsSum W_Eu * (maxRowL1 B_Eu_0 * maxRowL1 B_Eu_0)) +
      (39 * 39 * matAbsSum W_Eu * (maxRowL1 B_Eu_1 * maxRowL1 B_Eu_1))) +
    ((95 * 95 * matAbsSum W_T1u * (maxRowL1 B_T1u_0 * maxRowL1 B_T1u_0)) +
      (95 * 95 * matAbsSum W_T1u * (maxRowL1 B_T1u_1 * maxRowL1 B_T1u_1)) +
      (95 * 95 * matAbsSum W_T1u * (maxRowL1 B_T1u_2 * maxRowL1 B_T1u_2))) +
    ((70 * 70 * matAbsSum W_T2u * (maxRowL1 B_T2u_0 * maxRowL1 B_T2u_0)) +
      (70 * 70 * matAbsSum W_T2u * (maxRowL1 B_T2u_1 * maxRowL1 B_T2u_1)) +
      (70 * 70 * matAbsSum W_T2u * (maxRowL1 B_T2u_2 * maxRowL1 B_T2u_2))) +
    ((70 * 70 * matAbsSum W_T2g * (maxRowL1 B_T2g_0 * maxRowL1 B_T2g_0)) +
      (70 * 70 * matAbsSum W_T2g * (maxRowL1 B_T2g_1 * maxRowL1 B_T2g_1)) +
      (70 * 70 * matAbsSum W_T2g * (maxRowL1 B_T2g_2 * maxRowL1 B_T2g_2))) +
    ((50 * 50 * matAbsSum W_T1g * (maxRowL1 B_T1g_0 * maxRowL1 B_T1g_0)) +
      (50 * 50 * matAbsSum W_T1g * (maxRowL1 B_T1g_1 * maxRowL1 B_T1g_1)) +
      (50 * 50 * matAbsSum W_T1g * (maxRowL1 B_T1g_2 * maxRowL1 B_T1g_2)))
  )

private theorem gramL1Expr_le : Nat.ble gramL1Expr GRAM_L1_BOUND = true := by decide +kernel

theorem evalGramScaled_evenL1 (b c : Nat) (hb : b ≤ 8) (hc : c ≤ 8) :
    IsEvenIntPolyL1 17 GRAM_L1_BOUND (fun w0 => evalGramScaled w0 (b : ℝ) (c : ℝ)) := by
  have hm1 := checkMatMeta_sound 41 W_A1g R_A1g meta_A1g
  have hm2 := checkMatMeta_sound 16 W_A2g R_A2g meta_A2g
  have hm3 := checkMatMeta_sound 54 W_Eg R_Eg meta_Eg
  have hm4 := checkMatMeta_sound 31 W_A2u R_A2u meta_A2u
  have hm5 := checkMatMeta_sound 11 W_A1u R_A1u meta_A1u
  have hm6 := checkMatMeta_sound 39 W_Eu R_Eu meta_Eu
  have hm7 := checkMatMeta_sound 95 W_T1u R_T1u meta_T1u
  have hm8 := checkMatMeta_sound 70 W_T2u R_T2u meta_T2u
  have hm9 := checkMatMeta_sound 70 W_T2g R_T2g meta_T2g
  have hm10 := checkMatMeta_sound 50 W_T1g R_T1g meta_T1g
  have hq1 := evalQuadScaled_evenL1 0 0 0 41 b c hb hc W_A1g B_A1g_0 hm1.1 hm1.2.2.1 pd_A1g_0
  have hq2 := evalQuadScaled_evenL1 0 0 0 16 b c hb hc W_A2g B_A2g_0 hm2.1 hm2.2.2.1 pd_A2g_0
  have hq3a := (evalQuadScaled_evenL1 0 0 0 54 b c hb hc W_Eg B_Eg_0 hm3.1 hm3.2.2.1 pd_Eg_0).smul (3 : ℤ)
  have hq3b := evalQuadScaled_evenL1 0 0 0 54 b c hb hc W_Eg B_Eg_1 hm3.1 hm3.2.2.1 pd_Eg_1
  have hq4 := evalQuadScaled_evenL1 1 1 1 31 b c hb hc W_A2u B_A2u_0 hm4.1 hm4.2.2.1 pd_A2u_0
  have hq5 := evalQuadScaled_evenL1 1 1 1 11 b c hb hc W_A1u B_A1u_0 hm5.1 hm5.2.2.1 pd_A1u_0
  have hq6a := (evalQuadScaled_evenL1 1 1 1 39 b c hb hc W_Eu B_Eu_0 hm6.1 hm6.2.2.1 pd_Eu_0).smul (3 : ℤ)
  have hq6b := evalQuadScaled_evenL1 1 1 1 39 b c hb hc W_Eu B_Eu_1 hm6.1 hm6.2.2.1 pd_Eu_1
  have hq7 := ((evalQuadScaled_evenL1 1 0 0 95 b c hb hc W_T1u B_T1u_0 hm7.1 hm7.2.2.1 pd_T1u_0).add (evalQuadScaled_evenL1 0 1 0 95 b c hb hc W_T1u B_T1u_1 hm7.1 hm7.2.2.1 pd_T1u_1)).add (evalQuadScaled_evenL1 0 0 1 95 b c hb hc W_T1u B_T1u_2 hm7.1 hm7.2.2.1 pd_T1u_2)
  have hq8 := ((evalQuadScaled_evenL1 1 0 0 70 b c hb hc W_T2u B_T2u_0 hm8.1 hm8.2.2.1 pd_T2u_0).add (evalQuadScaled_evenL1 0 1 0 70 b c hb hc W_T2u B_T2u_1 hm8.1 hm8.2.2.1 pd_T2u_1)).add (evalQuadScaled_evenL1 0 0 1 70 b c hb hc W_T2u B_T2u_2 hm8.1 hm8.2.2.1 pd_T2u_2)
  have hq9 := ((evalQuadScaled_evenL1 0 1 1 70 b c hb hc W_T2g B_T2g_0 hm9.1 hm9.2.2.1 pd_T2g_0).add (evalQuadScaled_evenL1 1 0 1 70 b c hb hc W_T2g B_T2g_1 hm9.1 hm9.2.2.1 pd_T2g_1)).add (evalQuadScaled_evenL1 1 1 0 70 b c hb hc W_T2g B_T2g_2 hm9.1 hm9.2.2.1 pd_T2g_2)
  have h10 := ((evalQuadScaled_evenL1 0 1 1 50 b c hb hc W_T1g B_T1g_0 hm10.1 hm10.2.2.1 pd_T1g_0).add (evalQuadScaled_evenL1 1 0 1 50 b c hb hc W_T1g B_T1g_1 hm10.1 hm10.2.2.1 pd_T1g_1)).add (evalQuadScaled_evenL1 1 1 0 50 b c hb hc W_T1g B_T1g_2 hm10.1 hm10.2.2.1 pd_T1g_2)
  have htot := (((((((((hq1.add hq2).add (hq3a.add hq3b)).add hq4).add hq5).add (hq6a.add hq6b)).add hq7).add hq8).add hq9).add h10).smul (6 : ℤ)
  have hle : gramL1Expr ≤ GRAM_L1_BOUND := Nat.ble_eq.mp gramL1Expr_le
  exact htot.mono (le_refl 17) (by simpa [gramL1Expr] using hle)

end Tet
