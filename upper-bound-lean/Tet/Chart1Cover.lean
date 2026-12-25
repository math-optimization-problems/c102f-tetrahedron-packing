module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith


@[expose] public section

namespace Tet

def InTri2D (e : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (p1 p2 : ℝ) : Prop :=
  0 ≤ (e.1.1 : ℝ) * p1 + (e.1.2.1 : ℝ) * p2 + (e.1.2.2 : ℝ) ∧
  0 ≤ (e.2.1.1 : ℝ) * p1 + (e.2.1.2.1 : ℝ) * p2 + (e.2.1.2.2 : ℝ) ∧
  0 ≤ (e.2.2.1 : ℝ) * p1 + (e.2.2.2.1 : ℝ) * p2 + (e.2.2.2.2 : ℝ)

def leafEdges_b0 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((0, 1, 0), (-4, -4, 1), (1, 0, 0))
  | 1 => ((0, 1, 0), (-8, -16, 1), (1, 0, 0))
  | 2 => ((8, 16, -1), (-8, -8, 1), (1, 0, 0))
  | 3 => ((0, 1, 0), (-16, -32, 1), (1, 0, 0))
  | 4 => ((0, 1, 0), (-16, -32, 1), (1, 0, 0))
  | 5 => ((16, 32, -1), (-16, -16, 1), (1, 0, 0))
  | 6 => ((0, 1, 0), (-8, -16, 1), (16, 16, -1))
  | 7 => ((8, 16, -1), (-8, -8, 1), (1, 0, 0))
  | 8 => ((0, 1, 0), (-4, -8, 1), (8, 8, -1))
  | 9 => ((4, 8, -1), (-4, -4, 1), (1, 0, 0))
  | 10 => ((0, 1, 0), (-2, -4, 1), (4, 4, -1))
  | 11 => ((0, 1, 0), (-8, -12, 3), (4, 4, -1))
  | 12 => ((0, 1, 0), (-8, -12, 3), (4, 4, -1))
  | 13 => ((0, 1, 0), (-2, -4, 1), (8, 12, -3))
  | 14 => ((2, 4, -1), (-2, -2, 1), (-4, -12, 3))
  | 15 => ((4, 12, -3), (-2, -2, 1), (0, -4, 1))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b1 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((4, 12, -3), (-2, -2, 1), (0, -4, 1))
  | 1 => ((0, 4, -1), (-2, -2, 1), (1, 0, 0))
  | 2 => ((0, 1, 0), (-16, -16, 1), (1, -1, 0))
  | 3 => ((16, 16, -1), (-16, 0, 1), (1, -1, 0))
  | 4 => ((0, 1, 0), (-16, 0, 1), (1, -1, 0))
  | 5 => ((0, 1, 0), (-8, -8, 1), (16, 0, -1))
  | 6 => ((0, 1, 0), (-8, -8, 1), (16, 0, -1))
  | 7 => ((-1, 1, 0), (-32, -32, 1), (1, 0, 0))
  | 8 => ((-1, 1, 0), (0, -32, 1), (32, 32, -1))
  | 9 => ((-1, 1, 0), (16, -32, 1), (0, 32, -1))
  | 10 => ((-16, 32, -1), (0, -16, 1), (1, 0, 0))
  | 11 => ((-1, 1, 0), (0, -16, 1), (1, 0, 0))
  | 12 => ((0, 16, -1), (-8, -8, 1), (1, 0, 0))
  | 13 => ((0, 16, -1), (-8, -8, 1), (1, 0, 0))
  | 14 => ((0, 1, 0), (-8, -16, 1), (1, 0, 0))
  | 15 => ((8, 16, -1), (-8, -8, 1), (0, -16, 1))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b2 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((0, 16, -1), (-8, -8, 1), (1, 0, 0))
  | 1 => ((0, 16, -1), (-16, -32, 3), (1, 0, 0))
  | 2 => ((0, 16, -1), (-16, -32, 3), (1, 0, 0))
  | 3 => ((16, 32, -3), (-8, -8, 1), (0, -32, 3))
  | 4 => ((16, 32, -3), (-8, -8, 1), (0, -32, 3))
  | 5 => ((0, 32, -3), (-8, -8, 1), (1, 0, 0))
  | 6 => ((0, 32, -3), (-8, -8, 1), (1, 0, 0))
  | 7 => ((0, 32, -3), (-8, -8, 1), (1, 0, 0))
  | 8 => ((0, 1, 0), (-4, -12, 1), (8, 8, -1))
  | 9 => ((0, 1, 0), (-4, -12, 1), (8, 8, -1))
  | 10 => ((4, 12, -1), (-4, -8, 1), (0, -16, 1))
  | 11 => ((4, 12, -1), (-4, -8, 1), (0, -16, 1))
  | 12 => ((0, 16, -1), (-4, -8, 1), (8, 8, -1))
  | 13 => ((0, 16, -1), (-4, -8, 1), (8, 8, -1))
  | 14 => ((0, 1, 0), (-4, -8, 1), (8, 8, -1))
  | 15 => ((4, 8, -1), (-4, -4, 1), (0, -8, 1))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b3 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((4, 8, -1), (-4, -4, 1), (0, -8, 1))
  | 1 => ((4, 8, -1), (-4, -4, 1), (0, -8, 1))
  | 2 => ((0, 8, -1), (-4, -4, 1), (1, 0, 0))
  | 3 => ((0, 8, -1), (-4, -4, 1), (1, 0, 0))
  | 4 => ((0, 1, 0), (-4, -8, 1), (1, 0, 0))
  | 5 => ((0, 1, 0), (-4, -8, 1), (1, 0, 0))
  | 6 => ((4, 8, -1), (-4, -4, 1), (1, 0, 0))
  | 7 => ((0, 1, 0), (-8, -40, 3), (4, 4, -1))
  | 8 => ((8, 40, -3), (-8, -24, 3), (4, 4, -1))
  | 9 => ((8, 24, -3), (-8, -16, 3), (4, 4, -1))
  | 10 => ((0, 1, 0), (-2, -6, 1), (8, 16, -3))
  | 11 => ((2, 6, -1), (-2, -4, 1), (4, 4, -1))
  | 12 => ((0, 1, 0), (-8, -8, 3), (4, 0, -1))
  | 13 => ((0, 1, 0), (-2, -4, 1), (8, 8, -3))
  | 14 => ((0, 1, 0), (-2, -4, 1), (8, 8, -3))
  | 15 => ((-4, 0, 1), (-2, -4, 1), (4, 4, -1))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b4 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((2, 4, -1), (-2, -2, 1), (-4, -12, 3))
  | 1 => ((4, 12, -3), (-2, -2, 1), (0, -4, 1))
  | 2 => ((2, 4, -1), (-2, -2, 1), (0, -4, 1))
  | 3 => ((2, 4, -1), (-2, -2, 1), (0, -4, 1))
  | 4 => ((0, 4, -1), (-4, -8, 3), (1, 0, 0))
  | 5 => ((0, 4, -1), (-4, -8, 3), (1, 0, 0))
  | 6 => ((0, 4, -1), (-4, -8, 3), (1, 0, 0))
  | 7 => ((4, 8, -3), (-2, -2, 1), (1, 0, 0))
  | 8 => ((4, 8, -3), (-2, -2, 1), (0, -8, 3))
  | 9 => ((4, 8, -3), (-2, -2, 1), (0, -8, 3))
  | 10 => ((0, 8, -3), (-2, -2, 1), (1, 0, 0))
  | 11 => ((0, 8, -3), (-8, -16, 7), (1, 0, 0))
  | 12 => ((0, 8, -3), (-8, -16, 7), (1, 0, 0))
  | 13 => ((8, 16, -7), (-2, -2, 1), (1, 0, 0))
  | 14 => ((0, 1, 0), (-4, -12, 3), (2, 2, -1))
  | 15 => ((4, 12, -3), (-12, -28, 9), (2, 2, -1))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b5 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((12, 28, -9), (-4, -8, 3), (2, 2, -1))
  | 1 => ((0, 1, 0), (-1, -3, 1), (4, 8, -3))
  | 2 => ((1, 3, -1), (-1, -2, 1), (2, 2, -1))
  | 3 => ((0, 1, 0), (-4, -8, 3), (2, 0, -1))
  | 4 => ((4, 8, -3), (-4, -4, 3), (0, -8, 1))
  | 5 => ((0, 8, -1), (-8, -16, 7), (2, 0, -1))
  | 6 => ((8, 16, -7), (-4, -4, 3), (2, 0, -1))
  | 7 => ((0, 8, -1), (-4, -4, 3), (2, 0, -1))
  | 8 => ((0, 1, 0), (-8, -4, 5), (2, 0, -1))
  | 9 => ((0, 1, 0), (-8, -4, 5), (2, 0, -1))
  | 10 => ((0, 1, 0), (-4, -4, 3), (8, 4, -5))
  | 11 => ((0, 1, 0), (-1, -2, 1), (4, 0, -3))
  | 12 => ((-4, 0, 3), (0, -8, 1), (4, 4, -3))
  | 13 => ((0, 8, -1), (-1, -2, 1), (4, 4, -3))
  | 14 => ((0, 8, -1), (-1, -2, 1), (4, 4, -3))
  | 15 => ((0, 1, 0), (-8, -8, 7), (4, 0, -3))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b6 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((0, 1, 0), (-1, -2, 1), (8, -16, -7))
  | 1 => ((-8, 16, 7), (-1, -2, 1), (8, 0, -7))
  | 2 => ((-8, 0, 7), (-1, -2, 1), (8, 8, -7))
  | 3 => ((-4, 0, 3), (-1, -2, 1), (4, 4, -3))
  | 4 => ((-2, 0, 1), (0, -8, 1), (2, 2, -1))
  | 5 => ((0, 8, -1), (-4, -8, 3), (2, 2, -1))
  | 6 => ((0, 8, -1), (-4, -8, 3), (2, 2, -1))
  | 7 => ((-2, 0, 1), (-8, -16, 7), (8, 8, -5))
  | 8 => ((-2, 0, 1), (-8, -16, 7), (8, 8, -5))
  | 9 => ((-2, 0, 1), (0, -4, 1), (8, 16, -7))
  | 10 => ((-2, 0, 1), (0, -4, 1), (8, 8, -5))
  | 11 => ((-8, -8, 5), (0, -4, 1), (4, 8, -3))
  | 12 => ((-8, -8, 5), (0, -4, 1), (4, 8, -3))
  | 13 => ((-8, -8, 5), (0, -4, 1), (4, 8, -3))
  | 14 => ((-2, 0, 1), (0, -4, 1), (2, 2, -1))
  | 15 => ((-2, 0, 1), (0, -4, 1), (2, 2, -1))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b7 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((0, 4, -1), (-1, -2, 1), (2, 2, -1))
  | 1 => ((0, 4, -1), (-1, -2, 1), (2, 2, -1))
  | 2 => ((1, 2, -1), (-1, -1, 1), (0, -2, 1))
  | 3 => ((1, 2, -1), (0, 4, -1), (-2, -6, 3))
  | 4 => ((1, 2, -1), (0, 4, -1), (-2, -6, 3))
  | 5 => ((1, 2, -1), (-8, -8, 7), (0, -4, 1))
  | 6 => ((1, 2, -1), (-8, -8, 7), (0, -4, 1))
  | 7 => ((1, 2, -1), (-8, -8, 7), (0, -4, 1))
  | 8 => ((8, 8, -7), (-4, 0, 3), (0, -4, 1))
  | 9 => ((8, 8, -7), (-4, 0, 3), (-8, -16, 9))
  | 10 => ((8, 8, -7), (-4, 0, 3), (-8, -16, 9))
  | 11 => ((8, 16, -9), (-4, 0, 3), (0, -4, 1))
  | 12 => ((8, 16, -9), (-4, 0, 3), (0, -4, 1))
  | 13 => ((1, 2, -1), (-1, -1, 1), (0, -8, 1))
  | 14 => ((0, 8, -1), (-1, -1, 1), (4, 0, -3))
  | 15 => ((0, 8, -1), (-16, -16, 15), (4, 0, -3))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b8 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((0, 8, -1), (-16, -16, 15), (4, 0, -3))
  | 1 => ((0, 8, -1), (-8, -16, 9), (16, 16, -15))
  | 2 => ((0, 8, -1), (-8, -16, 9), (16, 16, -15))
  | 3 => ((0, 8, -1), (-8, -16, 9), (16, 16, -15))
  | 4 => ((8, 16, -9), (-1, -1, 1), (0, -16, 3))
  | 5 => ((8, 16, -9), (-16, 0, 13), (0, -16, 3))
  | 6 => ((8, 16, -9), (-16, 0, 13), (0, -16, 3))
  | 7 => ((8, 16, -9), (-1, -1, 1), (16, 0, -13))
  | 8 => ((8, 16, -9), (-1, -1, 1), (16, 0, -13))
  | 9 => ((0, 16, -3), (-1, -1, 1), (4, 0, -3))
  | 10 => ((0, 16, -3), (-1, -1, 1), (4, 0, -3))
  | 11 => ((0, 16, -3), (-1, -1, 1), (4, 0, -3))
  | 12 => ((1, 2, -1), (-4, 0, 3), (0, -4, 1))
  | 13 => ((1, 2, -1), (-8, 0, 7), (0, -8, 1))
  | 14 => ((1, 2, -1), (-1, -1, 1), (0, -16, 1))
  | 15 => ((0, 16, -1), (-1, -1, 1), (8, 0, -7))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b9 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((1, 2, -1), (-8, 0, 7), (0, -8, 1))
  | 1 => ((1, 2, -1), (-1, -1, 1), (-16, -48, 17))
  | 2 => ((16, 48, -17), (-1, -1, 1), (0, -16, 1))
  | 3 => ((0, 16, -1), (-1, -1, 1), (8, 0, -7))
  | 4 => ((0, 8, -1), (-1, -1, 1), (4, 0, -3))
  | 5 => ((2, 6, -3), (-1, -1, 1), (0, -2, 1))
  | 6 => ((2, 6, -3), (-1, -1, 1), (0, -2, 1))
  | 7 => ((0, 2, -1), (-2, -4, 3), (1, 0, 0))
  | 8 => ((0, 2, -1), (-2, -4, 3), (1, 0, 0))
  | 9 => ((0, 2, -1), (-2, -4, 3), (1, 0, 0))
  | 10 => ((2, 4, -3), (-1, -1, 1), (1, 0, 0))
  | 11 => ((2, 4, -3), (-1, -1, 1), (1, 0, 0))
  | 12 => ((2, 4, -3), (-1, -1, 1), (1, 0, 0))
  | 13 => ((0, 1, 0), (-4, -4, 1), (1, 0, 0))
  | 14 => ((0, 1, 0), (-8, -8, 1), (1, 0, 0))
  | 15 => ((0, 1, 0), (-16, -32, 1), (1, 0, 0))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b10 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((16, 32, -1), (-16, -16, 1), (1, 0, 0))
  | 1 => ((0, 1, 0), (-8, -16, 1), (16, 16, -1))
  | 2 => ((8, 16, -1), (-8, -8, 1), (1, 0, 0))
  | 3 => ((0, 1, 0), (-4, -8, 1), (8, 8, -1))
  | 4 => ((4, 8, -1), (-4, -4, 1), (1, 0, 0))
  | 5 => ((0, 1, 0), (-2, -4, 1), (4, 4, -1))
  | 6 => ((2, 4, -1), (-2, -2, 1), (0, -4, 1))
  | 7 => ((0, 4, -1), (-4, -8, 3), (1, 0, 0))
  | 8 => ((4, 8, -3), (-2, -2, 1), (0, -8, 3))
  | 9 => ((0, 8, -3), (-8, -16, 7), (1, 0, 0))
  | 10 => ((8, 16, -7), (-2, -2, 1), (0, -16, 7))
  | 11 => ((0, 16, -7), (-2, -2, 1), (1, 0, 0))
  | 12 => ((0, 16, -7), (-2, -2, 1), (1, 0, 0))
  | 13 => ((0, 16, -7), (-2, -2, 1), (1, 0, 0))
  | 14 => ((0, 8, -3), (-2, -2, 1), (1, 0, 0))
  | 15 => ((0, 4, -1), (-2, -2, 1), (1, 0, 0))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b11 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((2, 4, -1), (-2, -2, 1), (1, 0, 0))
  | 1 => ((0, 1, 0), (-8, -8, 5), (2, 0, -1))
  | 2 => ((0, 1, 0), (-8, -8, 5), (2, 0, -1))
  | 3 => ((0, 1, 0), (-8, -8, 5), (2, 0, -1))
  | 4 => ((8, 8, -5), (-8, -4, 5), (2, 0, -1))
  | 5 => ((8, 8, -5), (-8, -4, 5), (2, 0, -1))
  | 6 => ((0, 1, 0), (-4, -4, 3), (8, 4, -5))
  | 7 => ((0, 1, 0), (-4, -4, 3), (8, 4, -5))
  | 8 => ((0, 1, 0), (-4, -4, 3), (2, 0, -1))
  | 9 => ((0, 1, 0), (-1, -2, 1), (4, 0, -3))
  | 10 => ((-4, 0, 3), (-1, -2, 1), (4, 4, -3))
  | 11 => ((0, 1, 0), (-8, -8, 7), (4, 0, -3))
  | 12 => ((0, 1, 0), (-1, -2, 1), (8, 0, -7))
  | 13 => ((0, 1, 0), (-16, -16, 15), (8, 0, -7))
  | 14 => ((0, 1, 0), (-1, -2, 1), (16, 16, -15))
  | 15 => ((0, 1, 0), (-1, -2, 1), (16, 0, -15))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b12 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((-16, 0, 15), (-1, -2, 1), (16, 16, -15))
  | 1 => ((-8, 0, 7), (-1, -2, 1), (8, 8, -7))
  | 2 => ((-4, 0, 3), (-1, -2, 1), (4, 4, -3))
  | 3 => ((-2, 0, 1), (0, -4, 1), (2, 2, -1))
  | 4 => ((0, 4, -1), (-1, -2, 1), (4, 0, -1))
  | 5 => ((-4, 0, 1), (0, -8, 3), (2, 2, -1))
  | 6 => ((0, 8, -3), (-1, -2, 1), (2, 2, -1))
  | 7 => ((0, 8, -3), (-1, -2, 1), (2, 2, -1))
  | 8 => ((0, 8, -3), (-1, -2, 1), (2, 2, -1))
  | 9 => ((0, 4, -1), (-1, -2, 1), (2, 2, -1))
  | 10 => ((0, 1, 0), (-1, -2, 1), (2, 0, -1))
  | 11 => ((-2, 0, 1), (-1, -2, 1), (2, 2, -1))
  | 12 => ((1, 2, -1), (-8, -8, 5), (0, -2, 1))
  | 13 => ((1, 2, -1), (-8, -8, 5), (0, -2, 1))
  | 14 => ((1, 2, -1), (-8, -8, 5), (0, -2, 1))
  | 15 => ((8, 8, -5), (-4, 0, 1), (0, -2, 1))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b13 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((1, 2, -1), (-4, -4, 3), (4, 0, -1))
  | 1 => ((1, 2, -1), (-4, -4, 3), (0, -2, 1))
  | 2 => ((4, 4, -3), (-2, 0, 1), (0, -2, 1))
  | 3 => ((1, 2, -1), (-4, 0, 3), (0, -4, 1))
  | 4 => ((1, 2, -1), (-1, -1, 1), (-8, -24, 9))
  | 5 => ((8, 24, -9), (-1, -1, 1), (0, -8, 1))
  | 6 => ((0, 8, -1), (-1, -1, 1), (4, 0, -3))
  | 7 => ((1, 2, -1), (-4, 0, 3), (0, -4, 1))
  | 8 => ((1, 2, -1), (-1, -1, 1), (0, -8, 1))
  | 9 => ((1, 2, -1), (-8, 0, 7), (0, -8, 1))
  | 10 => ((1, 2, -1), (-1, -1, 1), (0, -16, 1))
  | 11 => ((1, 2, -1), (-16, 0, 15), (0, -16, 1))
  | 12 => ((1, 2, -1), (-1, -1, 1), (0, -32, 1))
  | 13 => ((0, 32, -1), (-1, -1, 1), (16, 0, -15))
  | 14 => ((0, 16, -1), (-1, -1, 1), (8, 0, -7))
  | 15 => ((0, 8, -1), (-1, -1, 1), (4, 0, -3))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b14 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((0, 4, -1), (-1, -1, 1), (2, 0, -1))
  | 1 => ((1, 2, -1), (0, 4, -1), (-2, -6, 3))
  | 2 => ((1, 2, -1), (-1, -1, 1), (-4, -12, 5))
  | 3 => ((4, 12, -5), (-1, -1, 1), (0, -4, 1))
  | 4 => ((2, 6, -3), (-1, -1, 1), (0, -2, 1))
  | 5 => ((0, 2, -1), (-16, -16, 9), (1, 0, 0))
  | 6 => ((0, 2, -1), (-16, -32, 17), (1, 0, 0))
  | 7 => ((16, 32, -17), (-16, -16, 9), (1, 0, 0))
  | 8 => ((16, 32, -17), (-16, -16, 9), (1, 0, 0))
  | 9 => ((0, 2, -1), (-8, -16, 9), (16, 16, -9))
  | 10 => ((0, 2, -1), (-8, -16, 9), (16, 16, -9))
  | 11 => ((8, 16, -9), (-8, -8, 5), (1, 0, 0))
  | 12 => ((0, 2, -1), (-8, -16, 9), (1, 0, 0))
  | 13 => ((8, 16, -9), (-8, -8, 5), (0, -16, 9))
  | 14 => ((0, 16, -9), (-8, -8, 5), (1, 0, 0))
  | 15 => ((0, 16, -9), (-8, -8, 5), (1, 0, 0))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b15 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((0, 16, -9), (-8, -8, 5), (1, 0, 0))
  | 1 => ((0, 2, -1), (-4, -8, 5), (8, 8, -5))
  | 2 => ((0, 2, -1), (-4, -8, 5), (8, 8, -5))
  | 3 => ((0, 2, -1), (-4, -8, 5), (8, 8, -5))
  | 4 => ((4, 8, -5), (-4, -4, 3), (0, -8, 5))
  | 5 => ((4, 8, -5), (-4, -4, 3), (0, -8, 5))
  | 6 => ((4, 8, -5), (-4, -4, 3), (0, -8, 5))
  | 7 => ((0, 8, -5), (-4, -4, 3), (1, 0, 0))
  | 8 => ((0, 8, -5), (-8, -16, 11), (1, 0, 0))
  | 9 => ((0, 8, -5), (-8, -16, 11), (1, 0, 0))
  | 10 => ((8, 16, -11), (-4, -4, 3), (1, 0, 0))
  | 11 => ((0, 2, -1), (-4, -8, 5), (1, 0, 0))
  | 12 => ((4, 8, -5), (-4, -4, 3), (1, 0, 0))
  | 13 => ((4, 8, -5), (-4, -4, 3), (1, 0, 0))
  | 14 => ((0, 2, -1), (-2, -4, 3), (4, 4, -3))
  | 15 => ((0, 2, -1), (-2, -4, 3), (4, 4, -3))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b16 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((0, 2, -1), (-2, -4, 3), (4, 4, -3))
  | 1 => ((2, 4, -3), (-1, -1, 1), (0, -4, 3))
  | 2 => ((2, 4, -3), (-1, -1, 1), (0, -4, 3))
  | 3 => ((2, 4, -3), (-1, -1, 1), (0, -4, 3))
  | 4 => ((2, 4, -3), (-1, -1, 1), (0, -4, 3))
  | 5 => ((0, 4, -3), (-4, -8, 7), (1, 0, 0))
  | 6 => ((0, 4, -3), (-4, -8, 7), (1, 0, 0))
  | 7 => ((4, 8, -7), (-1, -1, 1), (1, 0, 0))
  | 8 => ((4, 8, -7), (-1, -1, 1), (1, 0, 0))
  | 9 => ((0, 4, -3), (-4, -8, 7), (1, 0, 0))
  | 10 => ((0, 4, -3), (-4, -8, 7), (1, 0, 0))
  | 11 => ((4, 8, -7), (-1, -1, 1), (1, 0, 0))
  | 12 => ((0, 2, -1), (-2, -4, 3), (1, 0, 0))
  | 13 => ((2, 4, -3), (-1, -1, 1), (0, -4, 3))
  | 14 => ((0, 4, -3), (-4, -8, 7), (1, 0, 0))
  | 15 => ((4, 8, -7), (-1, -1, 1), (1, 0, 0))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges_b17 : Nat → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((0, 4, -3), (-1, -1, 1), (1, 0, 0))
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

def leafEdges (i : Nat) : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  match i / 16 with
  | 0 => leafEdges_b0 (i % 16)
  | 1 => leafEdges_b1 (i % 16)
  | 2 => leafEdges_b2 (i % 16)
  | 3 => leafEdges_b3 (i % 16)
  | 4 => leafEdges_b4 (i % 16)
  | 5 => leafEdges_b5 (i % 16)
  | 6 => leafEdges_b6 (i % 16)
  | 7 => leafEdges_b7 (i % 16)
  | 8 => leafEdges_b8 (i % 16)
  | 9 => leafEdges_b9 (i % 16)
  | 10 => leafEdges_b10 (i % 16)
  | 11 => leafEdges_b11 (i % 16)
  | 12 => leafEdges_b12 (i % 16)
  | 13 => leafEdges_b13 (i % 16)
  | 14 => leafEdges_b14 (i % 16)
  | 15 => leafEdges_b15 (i % 16)
  | 16 => leafEdges_b16 (i % 16)
  | 17 => leafEdges_b17 (i % 16)
  | _ => ((0, 0, -1), (0, 0, -1), (0, 0, -1))

private theorem leafEdges_0 : leafEdges 0 = ((0, 1, 0), (-4, -4, 1), (1, 0, 0)) := rfl
private theorem leafEdges_1 : leafEdges 1 = ((0, 1, 0), (-8, -16, 1), (1, 0, 0)) := rfl
private theorem leafEdges_2 : leafEdges 2 = ((8, 16, -1), (-8, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_3 : leafEdges 3 = ((0, 1, 0), (-16, -32, 1), (1, 0, 0)) := rfl
private theorem leafEdges_4 : leafEdges 4 = ((0, 1, 0), (-16, -32, 1), (1, 0, 0)) := rfl
private theorem leafEdges_5 : leafEdges 5 = ((16, 32, -1), (-16, -16, 1), (1, 0, 0)) := rfl
private theorem leafEdges_6 : leafEdges 6 = ((0, 1, 0), (-8, -16, 1), (16, 16, -1)) := rfl
private theorem leafEdges_7 : leafEdges 7 = ((8, 16, -1), (-8, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_8 : leafEdges 8 = ((0, 1, 0), (-4, -8, 1), (8, 8, -1)) := rfl
private theorem leafEdges_9 : leafEdges 9 = ((4, 8, -1), (-4, -4, 1), (1, 0, 0)) := rfl
private theorem leafEdges_10 : leafEdges 10 = ((0, 1, 0), (-2, -4, 1), (4, 4, -1)) := rfl
private theorem leafEdges_11 : leafEdges 11 = ((0, 1, 0), (-8, -12, 3), (4, 4, -1)) := rfl
private theorem leafEdges_12 : leafEdges 12 = ((0, 1, 0), (-8, -12, 3), (4, 4, -1)) := rfl
private theorem leafEdges_13 : leafEdges 13 = ((0, 1, 0), (-2, -4, 1), (8, 12, -3)) := rfl
private theorem leafEdges_14 : leafEdges 14 = ((2, 4, -1), (-2, -2, 1), (-4, -12, 3)) := rfl
private theorem leafEdges_15 : leafEdges 15 = ((4, 12, -3), (-2, -2, 1), (0, -4, 1)) := rfl
private theorem leafEdges_16 : leafEdges 16 = ((4, 12, -3), (-2, -2, 1), (0, -4, 1)) := rfl
private theorem leafEdges_17 : leafEdges 17 = ((0, 4, -1), (-2, -2, 1), (1, 0, 0)) := rfl
private theorem leafEdges_18 : leafEdges 18 = ((0, 1, 0), (-16, -16, 1), (1, -1, 0)) := rfl
private theorem leafEdges_19 : leafEdges 19 = ((16, 16, -1), (-16, 0, 1), (1, -1, 0)) := rfl
private theorem leafEdges_20 : leafEdges 20 = ((0, 1, 0), (-16, 0, 1), (1, -1, 0)) := rfl
private theorem leafEdges_21 : leafEdges 21 = ((0, 1, 0), (-8, -8, 1), (16, 0, -1)) := rfl
private theorem leafEdges_22 : leafEdges 22 = ((0, 1, 0), (-8, -8, 1), (16, 0, -1)) := rfl
private theorem leafEdges_23 : leafEdges 23 = ((-1, 1, 0), (-32, -32, 1), (1, 0, 0)) := rfl
private theorem leafEdges_24 : leafEdges 24 = ((-1, 1, 0), (0, -32, 1), (32, 32, -1)) := rfl
private theorem leafEdges_25 : leafEdges 25 = ((-1, 1, 0), (16, -32, 1), (0, 32, -1)) := rfl
private theorem leafEdges_26 : leafEdges 26 = ((-16, 32, -1), (0, -16, 1), (1, 0, 0)) := rfl
private theorem leafEdges_27 : leafEdges 27 = ((-1, 1, 0), (0, -16, 1), (1, 0, 0)) := rfl
private theorem leafEdges_28 : leafEdges 28 = ((0, 16, -1), (-8, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_29 : leafEdges 29 = ((0, 16, -1), (-8, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_30 : leafEdges 30 = ((0, 1, 0), (-8, -16, 1), (1, 0, 0)) := rfl
private theorem leafEdges_31 : leafEdges 31 = ((8, 16, -1), (-8, -8, 1), (0, -16, 1)) := rfl
private theorem leafEdges_32 : leafEdges 32 = ((0, 16, -1), (-8, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_33 : leafEdges 33 = ((0, 16, -1), (-16, -32, 3), (1, 0, 0)) := rfl
private theorem leafEdges_34 : leafEdges 34 = ((0, 16, -1), (-16, -32, 3), (1, 0, 0)) := rfl
private theorem leafEdges_35 : leafEdges 35 = ((16, 32, -3), (-8, -8, 1), (0, -32, 3)) := rfl
private theorem leafEdges_36 : leafEdges 36 = ((16, 32, -3), (-8, -8, 1), (0, -32, 3)) := rfl
private theorem leafEdges_37 : leafEdges 37 = ((0, 32, -3), (-8, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_38 : leafEdges 38 = ((0, 32, -3), (-8, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_39 : leafEdges 39 = ((0, 32, -3), (-8, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_40 : leafEdges 40 = ((0, 1, 0), (-4, -12, 1), (8, 8, -1)) := rfl
private theorem leafEdges_41 : leafEdges 41 = ((0, 1, 0), (-4, -12, 1), (8, 8, -1)) := rfl
private theorem leafEdges_42 : leafEdges 42 = ((4, 12, -1), (-4, -8, 1), (0, -16, 1)) := rfl
private theorem leafEdges_43 : leafEdges 43 = ((4, 12, -1), (-4, -8, 1), (0, -16, 1)) := rfl
private theorem leafEdges_44 : leafEdges 44 = ((0, 16, -1), (-4, -8, 1), (8, 8, -1)) := rfl
private theorem leafEdges_45 : leafEdges 45 = ((0, 16, -1), (-4, -8, 1), (8, 8, -1)) := rfl
private theorem leafEdges_46 : leafEdges 46 = ((0, 1, 0), (-4, -8, 1), (8, 8, -1)) := rfl
private theorem leafEdges_47 : leafEdges 47 = ((4, 8, -1), (-4, -4, 1), (0, -8, 1)) := rfl
private theorem leafEdges_48 : leafEdges 48 = ((4, 8, -1), (-4, -4, 1), (0, -8, 1)) := rfl
private theorem leafEdges_49 : leafEdges 49 = ((4, 8, -1), (-4, -4, 1), (0, -8, 1)) := rfl
private theorem leafEdges_50 : leafEdges 50 = ((0, 8, -1), (-4, -4, 1), (1, 0, 0)) := rfl
private theorem leafEdges_51 : leafEdges 51 = ((0, 8, -1), (-4, -4, 1), (1, 0, 0)) := rfl
private theorem leafEdges_52 : leafEdges 52 = ((0, 1, 0), (-4, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_53 : leafEdges 53 = ((0, 1, 0), (-4, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_54 : leafEdges 54 = ((4, 8, -1), (-4, -4, 1), (1, 0, 0)) := rfl
private theorem leafEdges_55 : leafEdges 55 = ((0, 1, 0), (-8, -40, 3), (4, 4, -1)) := rfl
private theorem leafEdges_56 : leafEdges 56 = ((8, 40, -3), (-8, -24, 3), (4, 4, -1)) := rfl
private theorem leafEdges_57 : leafEdges 57 = ((8, 24, -3), (-8, -16, 3), (4, 4, -1)) := rfl
private theorem leafEdges_58 : leafEdges 58 = ((0, 1, 0), (-2, -6, 1), (8, 16, -3)) := rfl
private theorem leafEdges_59 : leafEdges 59 = ((2, 6, -1), (-2, -4, 1), (4, 4, -1)) := rfl
private theorem leafEdges_60 : leafEdges 60 = ((0, 1, 0), (-8, -8, 3), (4, 0, -1)) := rfl
private theorem leafEdges_61 : leafEdges 61 = ((0, 1, 0), (-2, -4, 1), (8, 8, -3)) := rfl
private theorem leafEdges_62 : leafEdges 62 = ((0, 1, 0), (-2, -4, 1), (8, 8, -3)) := rfl
private theorem leafEdges_63 : leafEdges 63 = ((-4, 0, 1), (-2, -4, 1), (4, 4, -1)) := rfl
private theorem leafEdges_64 : leafEdges 64 = ((2, 4, -1), (-2, -2, 1), (-4, -12, 3)) := rfl
private theorem leafEdges_65 : leafEdges 65 = ((4, 12, -3), (-2, -2, 1), (0, -4, 1)) := rfl
private theorem leafEdges_66 : leafEdges 66 = ((2, 4, -1), (-2, -2, 1), (0, -4, 1)) := rfl
private theorem leafEdges_67 : leafEdges 67 = ((2, 4, -1), (-2, -2, 1), (0, -4, 1)) := rfl
private theorem leafEdges_68 : leafEdges 68 = ((0, 4, -1), (-4, -8, 3), (1, 0, 0)) := rfl
private theorem leafEdges_69 : leafEdges 69 = ((0, 4, -1), (-4, -8, 3), (1, 0, 0)) := rfl
private theorem leafEdges_70 : leafEdges 70 = ((0, 4, -1), (-4, -8, 3), (1, 0, 0)) := rfl
private theorem leafEdges_71 : leafEdges 71 = ((4, 8, -3), (-2, -2, 1), (1, 0, 0)) := rfl
private theorem leafEdges_72 : leafEdges 72 = ((4, 8, -3), (-2, -2, 1), (0, -8, 3)) := rfl
private theorem leafEdges_73 : leafEdges 73 = ((4, 8, -3), (-2, -2, 1), (0, -8, 3)) := rfl
private theorem leafEdges_74 : leafEdges 74 = ((0, 8, -3), (-2, -2, 1), (1, 0, 0)) := rfl
private theorem leafEdges_75 : leafEdges 75 = ((0, 8, -3), (-8, -16, 7), (1, 0, 0)) := rfl
private theorem leafEdges_76 : leafEdges 76 = ((0, 8, -3), (-8, -16, 7), (1, 0, 0)) := rfl
private theorem leafEdges_77 : leafEdges 77 = ((8, 16, -7), (-2, -2, 1), (1, 0, 0)) := rfl
private theorem leafEdges_78 : leafEdges 78 = ((0, 1, 0), (-4, -12, 3), (2, 2, -1)) := rfl
private theorem leafEdges_79 : leafEdges 79 = ((4, 12, -3), (-12, -28, 9), (2, 2, -1)) := rfl
private theorem leafEdges_80 : leafEdges 80 = ((12, 28, -9), (-4, -8, 3), (2, 2, -1)) := rfl
private theorem leafEdges_81 : leafEdges 81 = ((0, 1, 0), (-1, -3, 1), (4, 8, -3)) := rfl
private theorem leafEdges_82 : leafEdges 82 = ((1, 3, -1), (-1, -2, 1), (2, 2, -1)) := rfl
private theorem leafEdges_83 : leafEdges 83 = ((0, 1, 0), (-4, -8, 3), (2, 0, -1)) := rfl
private theorem leafEdges_84 : leafEdges 84 = ((4, 8, -3), (-4, -4, 3), (0, -8, 1)) := rfl
private theorem leafEdges_85 : leafEdges 85 = ((0, 8, -1), (-8, -16, 7), (2, 0, -1)) := rfl
private theorem leafEdges_86 : leafEdges 86 = ((8, 16, -7), (-4, -4, 3), (2, 0, -1)) := rfl
private theorem leafEdges_87 : leafEdges 87 = ((0, 8, -1), (-4, -4, 3), (2, 0, -1)) := rfl
private theorem leafEdges_88 : leafEdges 88 = ((0, 1, 0), (-8, -4, 5), (2, 0, -1)) := rfl
private theorem leafEdges_89 : leafEdges 89 = ((0, 1, 0), (-8, -4, 5), (2, 0, -1)) := rfl
private theorem leafEdges_90 : leafEdges 90 = ((0, 1, 0), (-4, -4, 3), (8, 4, -5)) := rfl
private theorem leafEdges_91 : leafEdges 91 = ((0, 1, 0), (-1, -2, 1), (4, 0, -3)) := rfl
private theorem leafEdges_92 : leafEdges 92 = ((-4, 0, 3), (0, -8, 1), (4, 4, -3)) := rfl
private theorem leafEdges_93 : leafEdges 93 = ((0, 8, -1), (-1, -2, 1), (4, 4, -3)) := rfl
private theorem leafEdges_94 : leafEdges 94 = ((0, 8, -1), (-1, -2, 1), (4, 4, -3)) := rfl
private theorem leafEdges_95 : leafEdges 95 = ((0, 1, 0), (-8, -8, 7), (4, 0, -3)) := rfl
private theorem leafEdges_96 : leafEdges 96 = ((0, 1, 0), (-1, -2, 1), (8, -16, -7)) := rfl
private theorem leafEdges_97 : leafEdges 97 = ((-8, 16, 7), (-1, -2, 1), (8, 0, -7)) := rfl
private theorem leafEdges_98 : leafEdges 98 = ((-8, 0, 7), (-1, -2, 1), (8, 8, -7)) := rfl
private theorem leafEdges_99 : leafEdges 99 = ((-4, 0, 3), (-1, -2, 1), (4, 4, -3)) := rfl
private theorem leafEdges_100 : leafEdges 100 = ((-2, 0, 1), (0, -8, 1), (2, 2, -1)) := rfl
private theorem leafEdges_101 : leafEdges 101 = ((0, 8, -1), (-4, -8, 3), (2, 2, -1)) := rfl
private theorem leafEdges_102 : leafEdges 102 = ((0, 8, -1), (-4, -8, 3), (2, 2, -1)) := rfl
private theorem leafEdges_103 : leafEdges 103 = ((-2, 0, 1), (-8, -16, 7), (8, 8, -5)) := rfl
private theorem leafEdges_104 : leafEdges 104 = ((-2, 0, 1), (-8, -16, 7), (8, 8, -5)) := rfl
private theorem leafEdges_105 : leafEdges 105 = ((-2, 0, 1), (0, -4, 1), (8, 16, -7)) := rfl
private theorem leafEdges_106 : leafEdges 106 = ((-2, 0, 1), (0, -4, 1), (8, 8, -5)) := rfl
private theorem leafEdges_107 : leafEdges 107 = ((-8, -8, 5), (0, -4, 1), (4, 8, -3)) := rfl
private theorem leafEdges_108 : leafEdges 108 = ((-8, -8, 5), (0, -4, 1), (4, 8, -3)) := rfl
private theorem leafEdges_109 : leafEdges 109 = ((-8, -8, 5), (0, -4, 1), (4, 8, -3)) := rfl
private theorem leafEdges_110 : leafEdges 110 = ((-2, 0, 1), (0, -4, 1), (2, 2, -1)) := rfl
private theorem leafEdges_111 : leafEdges 111 = ((-2, 0, 1), (0, -4, 1), (2, 2, -1)) := rfl
private theorem leafEdges_112 : leafEdges 112 = ((0, 4, -1), (-1, -2, 1), (2, 2, -1)) := rfl
private theorem leafEdges_113 : leafEdges 113 = ((0, 4, -1), (-1, -2, 1), (2, 2, -1)) := rfl
private theorem leafEdges_114 : leafEdges 114 = ((1, 2, -1), (-1, -1, 1), (0, -2, 1)) := rfl
private theorem leafEdges_115 : leafEdges 115 = ((1, 2, -1), (0, 4, -1), (-2, -6, 3)) := rfl
private theorem leafEdges_116 : leafEdges 116 = ((1, 2, -1), (0, 4, -1), (-2, -6, 3)) := rfl
private theorem leafEdges_117 : leafEdges 117 = ((1, 2, -1), (-8, -8, 7), (0, -4, 1)) := rfl
private theorem leafEdges_118 : leafEdges 118 = ((1, 2, -1), (-8, -8, 7), (0, -4, 1)) := rfl
private theorem leafEdges_119 : leafEdges 119 = ((1, 2, -1), (-8, -8, 7), (0, -4, 1)) := rfl
private theorem leafEdges_120 : leafEdges 120 = ((8, 8, -7), (-4, 0, 3), (0, -4, 1)) := rfl
private theorem leafEdges_121 : leafEdges 121 = ((8, 8, -7), (-4, 0, 3), (-8, -16, 9)) := rfl
private theorem leafEdges_122 : leafEdges 122 = ((8, 8, -7), (-4, 0, 3), (-8, -16, 9)) := rfl
private theorem leafEdges_123 : leafEdges 123 = ((8, 16, -9), (-4, 0, 3), (0, -4, 1)) := rfl
private theorem leafEdges_124 : leafEdges 124 = ((8, 16, -9), (-4, 0, 3), (0, -4, 1)) := rfl
private theorem leafEdges_125 : leafEdges 125 = ((1, 2, -1), (-1, -1, 1), (0, -8, 1)) := rfl
private theorem leafEdges_126 : leafEdges 126 = ((0, 8, -1), (-1, -1, 1), (4, 0, -3)) := rfl
private theorem leafEdges_127 : leafEdges 127 = ((0, 8, -1), (-16, -16, 15), (4, 0, -3)) := rfl
private theorem leafEdges_128 : leafEdges 128 = ((0, 8, -1), (-16, -16, 15), (4, 0, -3)) := rfl
private theorem leafEdges_129 : leafEdges 129 = ((0, 8, -1), (-8, -16, 9), (16, 16, -15)) := rfl
private theorem leafEdges_130 : leafEdges 130 = ((0, 8, -1), (-8, -16, 9), (16, 16, -15)) := rfl
private theorem leafEdges_131 : leafEdges 131 = ((0, 8, -1), (-8, -16, 9), (16, 16, -15)) := rfl
private theorem leafEdges_132 : leafEdges 132 = ((8, 16, -9), (-1, -1, 1), (0, -16, 3)) := rfl
private theorem leafEdges_133 : leafEdges 133 = ((8, 16, -9), (-16, 0, 13), (0, -16, 3)) := rfl
private theorem leafEdges_134 : leafEdges 134 = ((8, 16, -9), (-16, 0, 13), (0, -16, 3)) := rfl
private theorem leafEdges_135 : leafEdges 135 = ((8, 16, -9), (-1, -1, 1), (16, 0, -13)) := rfl
private theorem leafEdges_136 : leafEdges 136 = ((8, 16, -9), (-1, -1, 1), (16, 0, -13)) := rfl
private theorem leafEdges_137 : leafEdges 137 = ((0, 16, -3), (-1, -1, 1), (4, 0, -3)) := rfl
private theorem leafEdges_138 : leafEdges 138 = ((0, 16, -3), (-1, -1, 1), (4, 0, -3)) := rfl
private theorem leafEdges_139 : leafEdges 139 = ((0, 16, -3), (-1, -1, 1), (4, 0, -3)) := rfl
private theorem leafEdges_140 : leafEdges 140 = ((1, 2, -1), (-4, 0, 3), (0, -4, 1)) := rfl
private theorem leafEdges_141 : leafEdges 141 = ((1, 2, -1), (-8, 0, 7), (0, -8, 1)) := rfl
private theorem leafEdges_142 : leafEdges 142 = ((1, 2, -1), (-1, -1, 1), (0, -16, 1)) := rfl
private theorem leafEdges_143 : leafEdges 143 = ((0, 16, -1), (-1, -1, 1), (8, 0, -7)) := rfl
private theorem leafEdges_144 : leafEdges 144 = ((1, 2, -1), (-8, 0, 7), (0, -8, 1)) := rfl
private theorem leafEdges_145 : leafEdges 145 = ((1, 2, -1), (-1, -1, 1), (-16, -48, 17)) := rfl
private theorem leafEdges_146 : leafEdges 146 = ((16, 48, -17), (-1, -1, 1), (0, -16, 1)) := rfl
private theorem leafEdges_147 : leafEdges 147 = ((0, 16, -1), (-1, -1, 1), (8, 0, -7)) := rfl
private theorem leafEdges_148 : leafEdges 148 = ((0, 8, -1), (-1, -1, 1), (4, 0, -3)) := rfl
private theorem leafEdges_149 : leafEdges 149 = ((2, 6, -3), (-1, -1, 1), (0, -2, 1)) := rfl
private theorem leafEdges_150 : leafEdges 150 = ((2, 6, -3), (-1, -1, 1), (0, -2, 1)) := rfl
private theorem leafEdges_151 : leafEdges 151 = ((0, 2, -1), (-2, -4, 3), (1, 0, 0)) := rfl
private theorem leafEdges_152 : leafEdges 152 = ((0, 2, -1), (-2, -4, 3), (1, 0, 0)) := rfl
private theorem leafEdges_153 : leafEdges 153 = ((0, 2, -1), (-2, -4, 3), (1, 0, 0)) := rfl
private theorem leafEdges_154 : leafEdges 154 = ((2, 4, -3), (-1, -1, 1), (1, 0, 0)) := rfl
private theorem leafEdges_155 : leafEdges 155 = ((2, 4, -3), (-1, -1, 1), (1, 0, 0)) := rfl
private theorem leafEdges_156 : leafEdges 156 = ((2, 4, -3), (-1, -1, 1), (1, 0, 0)) := rfl
private theorem leafEdges_157 : leafEdges 157 = ((0, 1, 0), (-4, -4, 1), (1, 0, 0)) := rfl
private theorem leafEdges_158 : leafEdges 158 = ((0, 1, 0), (-8, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_159 : leafEdges 159 = ((0, 1, 0), (-16, -32, 1), (1, 0, 0)) := rfl
private theorem leafEdges_160 : leafEdges 160 = ((16, 32, -1), (-16, -16, 1), (1, 0, 0)) := rfl
private theorem leafEdges_161 : leafEdges 161 = ((0, 1, 0), (-8, -16, 1), (16, 16, -1)) := rfl
private theorem leafEdges_162 : leafEdges 162 = ((8, 16, -1), (-8, -8, 1), (1, 0, 0)) := rfl
private theorem leafEdges_163 : leafEdges 163 = ((0, 1, 0), (-4, -8, 1), (8, 8, -1)) := rfl
private theorem leafEdges_164 : leafEdges 164 = ((4, 8, -1), (-4, -4, 1), (1, 0, 0)) := rfl
private theorem leafEdges_165 : leafEdges 165 = ((0, 1, 0), (-2, -4, 1), (4, 4, -1)) := rfl
private theorem leafEdges_166 : leafEdges 166 = ((2, 4, -1), (-2, -2, 1), (0, -4, 1)) := rfl
private theorem leafEdges_167 : leafEdges 167 = ((0, 4, -1), (-4, -8, 3), (1, 0, 0)) := rfl
private theorem leafEdges_168 : leafEdges 168 = ((4, 8, -3), (-2, -2, 1), (0, -8, 3)) := rfl
private theorem leafEdges_169 : leafEdges 169 = ((0, 8, -3), (-8, -16, 7), (1, 0, 0)) := rfl
private theorem leafEdges_170 : leafEdges 170 = ((8, 16, -7), (-2, -2, 1), (0, -16, 7)) := rfl
private theorem leafEdges_171 : leafEdges 171 = ((0, 16, -7), (-2, -2, 1), (1, 0, 0)) := rfl
private theorem leafEdges_172 : leafEdges 172 = ((0, 16, -7), (-2, -2, 1), (1, 0, 0)) := rfl
private theorem leafEdges_173 : leafEdges 173 = ((0, 16, -7), (-2, -2, 1), (1, 0, 0)) := rfl
private theorem leafEdges_174 : leafEdges 174 = ((0, 8, -3), (-2, -2, 1), (1, 0, 0)) := rfl
private theorem leafEdges_175 : leafEdges 175 = ((0, 4, -1), (-2, -2, 1), (1, 0, 0)) := rfl
private theorem leafEdges_176 : leafEdges 176 = ((2, 4, -1), (-2, -2, 1), (1, 0, 0)) := rfl
private theorem leafEdges_177 : leafEdges 177 = ((0, 1, 0), (-8, -8, 5), (2, 0, -1)) := rfl
private theorem leafEdges_178 : leafEdges 178 = ((0, 1, 0), (-8, -8, 5), (2, 0, -1)) := rfl
private theorem leafEdges_179 : leafEdges 179 = ((0, 1, 0), (-8, -8, 5), (2, 0, -1)) := rfl
private theorem leafEdges_180 : leafEdges 180 = ((8, 8, -5), (-8, -4, 5), (2, 0, -1)) := rfl
private theorem leafEdges_181 : leafEdges 181 = ((8, 8, -5), (-8, -4, 5), (2, 0, -1)) := rfl
private theorem leafEdges_182 : leafEdges 182 = ((0, 1, 0), (-4, -4, 3), (8, 4, -5)) := rfl
private theorem leafEdges_183 : leafEdges 183 = ((0, 1, 0), (-4, -4, 3), (8, 4, -5)) := rfl
private theorem leafEdges_184 : leafEdges 184 = ((0, 1, 0), (-4, -4, 3), (2, 0, -1)) := rfl
private theorem leafEdges_185 : leafEdges 185 = ((0, 1, 0), (-1, -2, 1), (4, 0, -3)) := rfl
private theorem leafEdges_186 : leafEdges 186 = ((-4, 0, 3), (-1, -2, 1), (4, 4, -3)) := rfl
private theorem leafEdges_187 : leafEdges 187 = ((0, 1, 0), (-8, -8, 7), (4, 0, -3)) := rfl
private theorem leafEdges_188 : leafEdges 188 = ((0, 1, 0), (-1, -2, 1), (8, 0, -7)) := rfl
private theorem leafEdges_189 : leafEdges 189 = ((0, 1, 0), (-16, -16, 15), (8, 0, -7)) := rfl
private theorem leafEdges_190 : leafEdges 190 = ((0, 1, 0), (-1, -2, 1), (16, 16, -15)) := rfl
private theorem leafEdges_191 : leafEdges 191 = ((0, 1, 0), (-1, -2, 1), (16, 0, -15)) := rfl
private theorem leafEdges_192 : leafEdges 192 = ((-16, 0, 15), (-1, -2, 1), (16, 16, -15)) := rfl
private theorem leafEdges_193 : leafEdges 193 = ((-8, 0, 7), (-1, -2, 1), (8, 8, -7)) := rfl
private theorem leafEdges_194 : leafEdges 194 = ((-4, 0, 3), (-1, -2, 1), (4, 4, -3)) := rfl
private theorem leafEdges_195 : leafEdges 195 = ((-2, 0, 1), (0, -4, 1), (2, 2, -1)) := rfl
private theorem leafEdges_196 : leafEdges 196 = ((0, 4, -1), (-1, -2, 1), (4, 0, -1)) := rfl
private theorem leafEdges_197 : leafEdges 197 = ((-4, 0, 1), (0, -8, 3), (2, 2, -1)) := rfl
private theorem leafEdges_198 : leafEdges 198 = ((0, 8, -3), (-1, -2, 1), (2, 2, -1)) := rfl
private theorem leafEdges_199 : leafEdges 199 = ((0, 8, -3), (-1, -2, 1), (2, 2, -1)) := rfl
private theorem leafEdges_200 : leafEdges 200 = ((0, 8, -3), (-1, -2, 1), (2, 2, -1)) := rfl
private theorem leafEdges_201 : leafEdges 201 = ((0, 4, -1), (-1, -2, 1), (2, 2, -1)) := rfl
private theorem leafEdges_202 : leafEdges 202 = ((0, 1, 0), (-1, -2, 1), (2, 0, -1)) := rfl
private theorem leafEdges_203 : leafEdges 203 = ((-2, 0, 1), (-1, -2, 1), (2, 2, -1)) := rfl
private theorem leafEdges_204 : leafEdges 204 = ((1, 2, -1), (-8, -8, 5), (0, -2, 1)) := rfl
private theorem leafEdges_205 : leafEdges 205 = ((1, 2, -1), (-8, -8, 5), (0, -2, 1)) := rfl
private theorem leafEdges_206 : leafEdges 206 = ((1, 2, -1), (-8, -8, 5), (0, -2, 1)) := rfl
private theorem leafEdges_207 : leafEdges 207 = ((8, 8, -5), (-4, 0, 1), (0, -2, 1)) := rfl
private theorem leafEdges_208 : leafEdges 208 = ((1, 2, -1), (-4, -4, 3), (4, 0, -1)) := rfl
private theorem leafEdges_209 : leafEdges 209 = ((1, 2, -1), (-4, -4, 3), (0, -2, 1)) := rfl
private theorem leafEdges_210 : leafEdges 210 = ((4, 4, -3), (-2, 0, 1), (0, -2, 1)) := rfl
private theorem leafEdges_211 : leafEdges 211 = ((1, 2, -1), (-4, 0, 3), (0, -4, 1)) := rfl
private theorem leafEdges_212 : leafEdges 212 = ((1, 2, -1), (-1, -1, 1), (-8, -24, 9)) := rfl
private theorem leafEdges_213 : leafEdges 213 = ((8, 24, -9), (-1, -1, 1), (0, -8, 1)) := rfl
private theorem leafEdges_214 : leafEdges 214 = ((0, 8, -1), (-1, -1, 1), (4, 0, -3)) := rfl
private theorem leafEdges_215 : leafEdges 215 = ((1, 2, -1), (-4, 0, 3), (0, -4, 1)) := rfl
private theorem leafEdges_216 : leafEdges 216 = ((1, 2, -1), (-1, -1, 1), (0, -8, 1)) := rfl
private theorem leafEdges_217 : leafEdges 217 = ((1, 2, -1), (-8, 0, 7), (0, -8, 1)) := rfl
private theorem leafEdges_218 : leafEdges 218 = ((1, 2, -1), (-1, -1, 1), (0, -16, 1)) := rfl
private theorem leafEdges_219 : leafEdges 219 = ((1, 2, -1), (-16, 0, 15), (0, -16, 1)) := rfl
private theorem leafEdges_220 : leafEdges 220 = ((1, 2, -1), (-1, -1, 1), (0, -32, 1)) := rfl
private theorem leafEdges_221 : leafEdges 221 = ((0, 32, -1), (-1, -1, 1), (16, 0, -15)) := rfl
private theorem leafEdges_222 : leafEdges 222 = ((0, 16, -1), (-1, -1, 1), (8, 0, -7)) := rfl
private theorem leafEdges_223 : leafEdges 223 = ((0, 8, -1), (-1, -1, 1), (4, 0, -3)) := rfl
private theorem leafEdges_224 : leafEdges 224 = ((0, 4, -1), (-1, -1, 1), (2, 0, -1)) := rfl
private theorem leafEdges_225 : leafEdges 225 = ((1, 2, -1), (0, 4, -1), (-2, -6, 3)) := rfl
private theorem leafEdges_226 : leafEdges 226 = ((1, 2, -1), (-1, -1, 1), (-4, -12, 5)) := rfl
private theorem leafEdges_227 : leafEdges 227 = ((4, 12, -5), (-1, -1, 1), (0, -4, 1)) := rfl
private theorem leafEdges_228 : leafEdges 228 = ((2, 6, -3), (-1, -1, 1), (0, -2, 1)) := rfl
private theorem leafEdges_229 : leafEdges 229 = ((0, 2, -1), (-16, -16, 9), (1, 0, 0)) := rfl
private theorem leafEdges_230 : leafEdges 230 = ((0, 2, -1), (-16, -32, 17), (1, 0, 0)) := rfl
private theorem leafEdges_231 : leafEdges 231 = ((16, 32, -17), (-16, -16, 9), (1, 0, 0)) := rfl
private theorem leafEdges_232 : leafEdges 232 = ((16, 32, -17), (-16, -16, 9), (1, 0, 0)) := rfl
private theorem leafEdges_233 : leafEdges 233 = ((0, 2, -1), (-8, -16, 9), (16, 16, -9)) := rfl
private theorem leafEdges_234 : leafEdges 234 = ((0, 2, -1), (-8, -16, 9), (16, 16, -9)) := rfl
private theorem leafEdges_235 : leafEdges 235 = ((8, 16, -9), (-8, -8, 5), (1, 0, 0)) := rfl
private theorem leafEdges_236 : leafEdges 236 = ((0, 2, -1), (-8, -16, 9), (1, 0, 0)) := rfl
private theorem leafEdges_237 : leafEdges 237 = ((8, 16, -9), (-8, -8, 5), (0, -16, 9)) := rfl
private theorem leafEdges_238 : leafEdges 238 = ((0, 16, -9), (-8, -8, 5), (1, 0, 0)) := rfl
private theorem leafEdges_239 : leafEdges 239 = ((0, 16, -9), (-8, -8, 5), (1, 0, 0)) := rfl
private theorem leafEdges_240 : leafEdges 240 = ((0, 16, -9), (-8, -8, 5), (1, 0, 0)) := rfl
private theorem leafEdges_241 : leafEdges 241 = ((0, 2, -1), (-4, -8, 5), (8, 8, -5)) := rfl
private theorem leafEdges_242 : leafEdges 242 = ((0, 2, -1), (-4, -8, 5), (8, 8, -5)) := rfl
private theorem leafEdges_243 : leafEdges 243 = ((0, 2, -1), (-4, -8, 5), (8, 8, -5)) := rfl
private theorem leafEdges_244 : leafEdges 244 = ((4, 8, -5), (-4, -4, 3), (0, -8, 5)) := rfl
private theorem leafEdges_245 : leafEdges 245 = ((4, 8, -5), (-4, -4, 3), (0, -8, 5)) := rfl
private theorem leafEdges_246 : leafEdges 246 = ((4, 8, -5), (-4, -4, 3), (0, -8, 5)) := rfl
private theorem leafEdges_247 : leafEdges 247 = ((0, 8, -5), (-4, -4, 3), (1, 0, 0)) := rfl
private theorem leafEdges_248 : leafEdges 248 = ((0, 8, -5), (-8, -16, 11), (1, 0, 0)) := rfl
private theorem leafEdges_249 : leafEdges 249 = ((0, 8, -5), (-8, -16, 11), (1, 0, 0)) := rfl
private theorem leafEdges_250 : leafEdges 250 = ((8, 16, -11), (-4, -4, 3), (1, 0, 0)) := rfl
private theorem leafEdges_251 : leafEdges 251 = ((0, 2, -1), (-4, -8, 5), (1, 0, 0)) := rfl
private theorem leafEdges_252 : leafEdges 252 = ((4, 8, -5), (-4, -4, 3), (1, 0, 0)) := rfl
private theorem leafEdges_253 : leafEdges 253 = ((4, 8, -5), (-4, -4, 3), (1, 0, 0)) := rfl
private theorem leafEdges_254 : leafEdges 254 = ((0, 2, -1), (-2, -4, 3), (4, 4, -3)) := rfl
private theorem leafEdges_255 : leafEdges 255 = ((0, 2, -1), (-2, -4, 3), (4, 4, -3)) := rfl
private theorem leafEdges_256 : leafEdges 256 = ((0, 2, -1), (-2, -4, 3), (4, 4, -3)) := rfl
private theorem leafEdges_257 : leafEdges 257 = ((2, 4, -3), (-1, -1, 1), (0, -4, 3)) := rfl
private theorem leafEdges_258 : leafEdges 258 = ((2, 4, -3), (-1, -1, 1), (0, -4, 3)) := rfl
private theorem leafEdges_259 : leafEdges 259 = ((2, 4, -3), (-1, -1, 1), (0, -4, 3)) := rfl
private theorem leafEdges_260 : leafEdges 260 = ((2, 4, -3), (-1, -1, 1), (0, -4, 3)) := rfl
private theorem leafEdges_261 : leafEdges 261 = ((0, 4, -3), (-4, -8, 7), (1, 0, 0)) := rfl
private theorem leafEdges_262 : leafEdges 262 = ((0, 4, -3), (-4, -8, 7), (1, 0, 0)) := rfl
private theorem leafEdges_263 : leafEdges 263 = ((4, 8, -7), (-1, -1, 1), (1, 0, 0)) := rfl
private theorem leafEdges_264 : leafEdges 264 = ((4, 8, -7), (-1, -1, 1), (1, 0, 0)) := rfl
private theorem leafEdges_265 : leafEdges 265 = ((0, 4, -3), (-4, -8, 7), (1, 0, 0)) := rfl
private theorem leafEdges_266 : leafEdges 266 = ((0, 4, -3), (-4, -8, 7), (1, 0, 0)) := rfl
private theorem leafEdges_267 : leafEdges 267 = ((4, 8, -7), (-1, -1, 1), (1, 0, 0)) := rfl
private theorem leafEdges_268 : leafEdges 268 = ((0, 2, -1), (-2, -4, 3), (1, 0, 0)) := rfl
private theorem leafEdges_269 : leafEdges 269 = ((2, 4, -3), (-1, -1, 1), (0, -4, 3)) := rfl
private theorem leafEdges_270 : leafEdges 270 = ((0, 4, -3), (-4, -8, 7), (1, 0, 0)) := rfl
private theorem leafEdges_271 : leafEdges 271 = ((4, 8, -7), (-1, -1, 1), (1, 0, 0)) := rfl
private theorem leafEdges_272 : leafEdges 272 = ((0, 4, -3), (-1, -1, 1), (1, 0, 0)) := rfl

noncomputable def leafVLo_b0 : Nat → ℝ
  | 0 => (0 : ℝ)
  | 1 => ((1 : ℝ) / 8)
  | 2 => ((1 : ℝ) / 8)
  | 3 => ((3 : ℝ) / 16)
  | 4 => ((7 : ℝ) / 32)
  | 5 => ((3 : ℝ) / 16)
  | 6 => ((3 : ℝ) / 16)
  | 7 => ((3 : ℝ) / 16)
  | 8 => ((1 : ℝ) / 8)
  | 9 => ((1 : ℝ) / 8)
  | 10 => (0 : ℝ)
  | 11 => ((1 : ℝ) / 8)
  | 12 => ((3 : ℝ) / 16)
  | 13 => ((1 : ℝ) / 8)
  | 14 => (0 : ℝ)
  | 15 => (0 : ℝ)
  | _ => 1

noncomputable def leafVLo_b1 : Nat → ℝ
  | 0 => ((1 : ℝ) / 8)
  | 1 => (0 : ℝ)
  | 2 => ((1 : ℝ) / 4)
  | 3 => ((1 : ℝ) / 4)
  | 4 => ((9 : ℝ) / 32)
  | 5 => ((1 : ℝ) / 4)
  | 6 => ((9 : ℝ) / 32)
  | 7 => ((1 : ℝ) / 4)
  | 8 => ((1 : ℝ) / 4)
  | 9 => ((1 : ℝ) / 4)
  | 10 => ((1 : ℝ) / 4)
  | 11 => ((9 : ℝ) / 32)
  | 12 => ((1 : ℝ) / 4)
  | 13 => ((9 : ℝ) / 32)
  | 14 => ((5 : ℝ) / 16)
  | 15 => ((5 : ℝ) / 16)
  | _ => 1

noncomputable def leafVLo_b2 : Nat → ℝ
  | 0 => ((5 : ℝ) / 16)
  | 1 => ((11 : ℝ) / 32)
  | 2 => ((23 : ℝ) / 64)
  | 3 => ((11 : ℝ) / 32)
  | 4 => ((23 : ℝ) / 64)
  | 5 => ((11 : ℝ) / 32)
  | 6 => ((45 : ℝ) / 128)
  | 7 => ((23 : ℝ) / 64)
  | 8 => ((1 : ℝ) / 4)
  | 9 => ((9 : ℝ) / 32)
  | 10 => ((1 : ℝ) / 4)
  | 11 => ((9 : ℝ) / 32)
  | 12 => ((1 : ℝ) / 4)
  | 13 => ((9 : ℝ) / 32)
  | 14 => ((5 : ℝ) / 16)
  | 15 => ((1 : ℝ) / 4)
  | _ => 1

noncomputable def leafVLo_b3 : Nat → ℝ
  | 0 => ((9 : ℝ) / 32)
  | 1 => ((5 : ℝ) / 16)
  | 2 => ((1 : ℝ) / 4)
  | 3 => ((5 : ℝ) / 16)
  | 4 => ((3 : ℝ) / 8)
  | 5 => ((7 : ℝ) / 16)
  | 6 => ((3 : ℝ) / 8)
  | 7 => ((1 : ℝ) / 4)
  | 8 => ((1 : ℝ) / 4)
  | 9 => ((1 : ℝ) / 4)
  | 10 => ((1 : ℝ) / 4)
  | 11 => ((1 : ℝ) / 4)
  | 12 => ((3 : ℝ) / 8)
  | 13 => ((3 : ℝ) / 8)
  | 14 => ((7 : ℝ) / 16)
  | 15 => ((3 : ℝ) / 8)
  | _ => 1

noncomputable def leafVLo_b4 : Nat → ℝ
  | 0 => ((1 : ℝ) / 4)
  | 1 => ((1 : ℝ) / 4)
  | 2 => ((3 : ℝ) / 8)
  | 3 => ((7 : ℝ) / 16)
  | 4 => ((1 : ℝ) / 4)
  | 5 => ((3 : ℝ) / 8)
  | 6 => ((7 : ℝ) / 16)
  | 7 => ((1 : ℝ) / 4)
  | 8 => ((3 : ℝ) / 8)
  | 9 => ((7 : ℝ) / 16)
  | 10 => ((3 : ℝ) / 8)
  | 11 => ((7 : ℝ) / 16)
  | 12 => ((15 : ℝ) / 32)
  | 13 => ((7 : ℝ) / 16)
  | 14 => (0 : ℝ)
  | 15 => (0 : ℝ)
  | _ => 1

noncomputable def leafVLo_b5 : Nat → ℝ
  | 0 => (0 : ℝ)
  | 1 => (0 : ℝ)
  | 2 => (0 : ℝ)
  | 3 => ((1 : ℝ) / 4)
  | 4 => ((1 : ℝ) / 4)
  | 5 => ((1 : ℝ) / 4)
  | 6 => ((1 : ℝ) / 4)
  | 7 => ((5 : ℝ) / 16)
  | 8 => ((3 : ℝ) / 8)
  | 9 => ((7 : ℝ) / 16)
  | 10 => ((3 : ℝ) / 8)
  | 11 => ((1 : ℝ) / 4)
  | 12 => ((1 : ℝ) / 4)
  | 13 => ((1 : ℝ) / 4)
  | 14 => ((5 : ℝ) / 16)
  | 15 => ((3 : ℝ) / 8)
  | _ => 1

noncomputable def leafVLo_b6 : Nat → ℝ
  | 0 => ((3 : ℝ) / 8)
  | 1 => ((3 : ℝ) / 8)
  | 2 => ((3 : ℝ) / 8)
  | 3 => ((3 : ℝ) / 8)
  | 4 => ((1 : ℝ) / 4)
  | 5 => ((1 : ℝ) / 4)
  | 6 => ((5 : ℝ) / 16)
  | 7 => ((1 : ℝ) / 4)
  | 8 => ((9 : ℝ) / 32)
  | 9 => ((1 : ℝ) / 4)
  | 10 => ((5 : ℝ) / 16)
  | 11 => ((1 : ℝ) / 4)
  | 12 => ((9 : ℝ) / 32)
  | 13 => ((5 : ℝ) / 16)
  | 14 => ((3 : ℝ) / 8)
  | 15 => ((7 : ℝ) / 16)
  | _ => 1

noncomputable def leafVLo_b7 : Nat → ℝ
  | 0 => ((1 : ℝ) / 4)
  | 1 => ((3 : ℝ) / 8)
  | 2 => (0 : ℝ)
  | 3 => ((1 : ℝ) / 4)
  | 4 => ((3 : ℝ) / 8)
  | 5 => ((1 : ℝ) / 4)
  | 6 => ((5 : ℝ) / 16)
  | 7 => ((11 : ℝ) / 32)
  | 8 => ((1 : ℝ) / 4)
  | 9 => ((5 : ℝ) / 16)
  | 10 => ((11 : ℝ) / 32)
  | 11 => ((5 : ℝ) / 16)
  | 12 => ((11 : ℝ) / 32)
  | 13 => ((1 : ℝ) / 4)
  | 14 => ((1 : ℝ) / 4)
  | 15 => ((5 : ℝ) / 16)
  | _ => 1

noncomputable def leafVLo_b8 : Nat → ℝ
  | 0 => ((11 : ℝ) / 32)
  | 1 => ((5 : ℝ) / 16)
  | 2 => ((11 : ℝ) / 32)
  | 3 => ((23 : ℝ) / 64)
  | 4 => ((5 : ℝ) / 16)
  | 5 => ((11 : ℝ) / 32)
  | 6 => ((23 : ℝ) / 64)
  | 7 => ((11 : ℝ) / 32)
  | 8 => ((23 : ℝ) / 64)
  | 9 => ((5 : ℝ) / 16)
  | 10 => ((11 : ℝ) / 32)
  | 11 => ((23 : ℝ) / 64)
  | 12 => ((3 : ℝ) / 8)
  | 13 => ((3 : ℝ) / 8)
  | 14 => ((3 : ℝ) / 8)
  | 15 => ((3 : ℝ) / 8)
  | _ => 1

noncomputable def leafVLo_b9 : Nat → ℝ
  | 0 => ((7 : ℝ) / 16)
  | 1 => ((7 : ℝ) / 16)
  | 2 => ((7 : ℝ) / 16)
  | 3 => ((7 : ℝ) / 16)
  | 4 => ((3 : ℝ) / 8)
  | 5 => ((1 : ℝ) / 4)
  | 6 => ((3 : ℝ) / 8)
  | 7 => (0 : ℝ)
  | 8 => ((1 : ℝ) / 4)
  | 9 => ((3 : ℝ) / 8)
  | 10 => (0 : ℝ)
  | 11 => ((1 : ℝ) / 4)
  | 12 => ((3 : ℝ) / 8)
  | 13 => ((1 : ℝ) / 2)
  | 14 => ((3 : ℝ) / 4)
  | 15 => ((7 : ℝ) / 8)
  | _ => 1

noncomputable def leafVLo_b10 : Nat → ℝ
  | 0 => ((7 : ℝ) / 8)
  | 1 => ((7 : ℝ) / 8)
  | 2 => ((7 : ℝ) / 8)
  | 3 => ((3 : ℝ) / 4)
  | 4 => ((3 : ℝ) / 4)
  | 5 => ((1 : ℝ) / 2)
  | 6 => ((1 : ℝ) / 2)
  | 7 => ((1 : ℝ) / 2)
  | 8 => ((1 : ℝ) / 2)
  | 9 => ((1 : ℝ) / 2)
  | 10 => ((1 : ℝ) / 2)
  | 11 => ((1 : ℝ) / 2)
  | 12 => ((33 : ℝ) / 64)
  | 13 => ((17 : ℝ) / 32)
  | 14 => ((9 : ℝ) / 16)
  | 15 => ((5 : ℝ) / 8)
  | _ => 1

noncomputable def leafVLo_b11 : Nat → ℝ
  | 0 => ((3 : ℝ) / 4)
  | 1 => ((1 : ℝ) / 2)
  | 2 => ((17 : ℝ) / 32)
  | 3 => ((9 : ℝ) / 16)
  | 4 => ((1 : ℝ) / 2)
  | 5 => ((9 : ℝ) / 16)
  | 6 => ((1 : ℝ) / 2)
  | 7 => ((9 : ℝ) / 16)
  | 8 => ((5 : ℝ) / 8)
  | 9 => ((1 : ℝ) / 2)
  | 10 => ((1 : ℝ) / 2)
  | 11 => ((5 : ℝ) / 8)
  | 12 => ((5 : ℝ) / 8)
  | 13 => ((11 : ℝ) / 16)
  | 14 => ((11 : ℝ) / 16)
  | 15 => ((23 : ℝ) / 32)
  | _ => 1

noncomputable def leafVLo_b12 : Nat → ℝ
  | 0 => ((23 : ℝ) / 32)
  | 1 => ((5 : ℝ) / 8)
  | 2 => ((5 : ℝ) / 8)
  | 3 => ((1 : ℝ) / 2)
  | 4 => ((1 : ℝ) / 2)
  | 5 => ((1 : ℝ) / 2)
  | 6 => ((1 : ℝ) / 2)
  | 7 => ((17 : ℝ) / 32)
  | 8 => ((9 : ℝ) / 16)
  | 9 => ((5 : ℝ) / 8)
  | 10 => ((3 : ℝ) / 4)
  | 11 => ((3 : ℝ) / 4)
  | 12 => ((1 : ℝ) / 2)
  | 13 => ((17 : ℝ) / 32)
  | 14 => ((9 : ℝ) / 16)
  | 15 => ((1 : ℝ) / 2)
  | _ => 1

noncomputable def leafVLo_b13 : Nat → ℝ
  | 0 => ((1 : ℝ) / 2)
  | 1 => ((5 : ℝ) / 8)
  | 2 => ((1 : ℝ) / 2)
  | 3 => ((1 : ℝ) / 2)
  | 4 => ((1 : ℝ) / 2)
  | 5 => ((1 : ℝ) / 2)
  | 6 => ((1 : ℝ) / 2)
  | 7 => ((5 : ℝ) / 8)
  | 8 => ((5 : ℝ) / 8)
  | 9 => ((11 : ℝ) / 16)
  | 10 => ((11 : ℝ) / 16)
  | 11 => ((23 : ℝ) / 32)
  | 12 => ((23 : ℝ) / 32)
  | 13 => ((23 : ℝ) / 32)
  | 14 => ((11 : ℝ) / 16)
  | 15 => ((5 : ℝ) / 8)
  | _ => 1

noncomputable def leafVLo_b14 : Nat → ℝ
  | 0 => ((1 : ℝ) / 2)
  | 1 => ((3 : ℝ) / 4)
  | 2 => ((3 : ℝ) / 4)
  | 3 => ((3 : ℝ) / 4)
  | 4 => ((3 : ℝ) / 4)
  | 5 => ((1 : ℝ) / 2)
  | 6 => ((17 : ℝ) / 32)
  | 7 => ((17 : ℝ) / 32)
  | 8 => ((35 : ℝ) / 64)
  | 9 => ((1 : ℝ) / 2)
  | 10 => ((17 : ℝ) / 32)
  | 11 => ((1 : ℝ) / 2)
  | 12 => ((9 : ℝ) / 16)
  | 13 => ((9 : ℝ) / 16)
  | 14 => ((9 : ℝ) / 16)
  | 15 => ((37 : ℝ) / 64)
  | _ => 1

noncomputable def leafVLo_b15 : Nat → ℝ
  | 0 => ((19 : ℝ) / 32)
  | 1 => ((1 : ℝ) / 2)
  | 2 => ((9 : ℝ) / 16)
  | 3 => ((19 : ℝ) / 32)
  | 4 => ((1 : ℝ) / 2)
  | 5 => ((9 : ℝ) / 16)
  | 6 => ((19 : ℝ) / 32)
  | 7 => ((1 : ℝ) / 2)
  | 8 => ((9 : ℝ) / 16)
  | 9 => ((19 : ℝ) / 32)
  | 10 => ((9 : ℝ) / 16)
  | 11 => ((5 : ℝ) / 8)
  | 12 => ((5 : ℝ) / 8)
  | 13 => ((11 : ℝ) / 16)
  | 14 => ((1 : ℝ) / 2)
  | 15 => ((5 : ℝ) / 8)
  | _ => 1

noncomputable def leafVLo_b16 : Nat → ℝ
  | 0 => ((11 : ℝ) / 16)
  | 1 => ((1 : ℝ) / 2)
  | 2 => ((9 : ℝ) / 16)
  | 3 => ((5 : ℝ) / 8)
  | 4 => ((11 : ℝ) / 16)
  | 5 => ((1 : ℝ) / 2)
  | 6 => ((9 : ℝ) / 16)
  | 7 => ((1 : ℝ) / 2)
  | 8 => ((9 : ℝ) / 16)
  | 9 => ((5 : ℝ) / 8)
  | 10 => ((11 : ℝ) / 16)
  | 11 => ((5 : ℝ) / 8)
  | 12 => ((3 : ℝ) / 4)
  | 13 => ((3 : ℝ) / 4)
  | 14 => ((3 : ℝ) / 4)
  | 15 => ((3 : ℝ) / 4)
  | _ => 1

noncomputable def leafVLo_b17 : Nat → ℝ
  | 0 => ((7 : ℝ) / 8)
  | _ => 1

noncomputable def leafVLo (i : Nat) : ℝ :=
  match i / 16 with
  | 0 => leafVLo_b0 (i % 16)
  | 1 => leafVLo_b1 (i % 16)
  | 2 => leafVLo_b2 (i % 16)
  | 3 => leafVLo_b3 (i % 16)
  | 4 => leafVLo_b4 (i % 16)
  | 5 => leafVLo_b5 (i % 16)
  | 6 => leafVLo_b6 (i % 16)
  | 7 => leafVLo_b7 (i % 16)
  | 8 => leafVLo_b8 (i % 16)
  | 9 => leafVLo_b9 (i % 16)
  | 10 => leafVLo_b10 (i % 16)
  | 11 => leafVLo_b11 (i % 16)
  | 12 => leafVLo_b12 (i % 16)
  | 13 => leafVLo_b13 (i % 16)
  | 14 => leafVLo_b14 (i % 16)
  | 15 => leafVLo_b15 (i % 16)
  | 16 => leafVLo_b16 (i % 16)
  | 17 => leafVLo_b17 (i % 16)
  | _ => 1

private theorem leafVLo_0 : leafVLo 0 = (0 : ℝ) := rfl
private theorem leafVLo_1 : leafVLo 1 = ((1 : ℝ) / 8) := rfl
private theorem leafVLo_2 : leafVLo 2 = ((1 : ℝ) / 8) := rfl
private theorem leafVLo_3 : leafVLo 3 = ((3 : ℝ) / 16) := rfl
private theorem leafVLo_4 : leafVLo 4 = ((7 : ℝ) / 32) := rfl
private theorem leafVLo_5 : leafVLo 5 = ((3 : ℝ) / 16) := rfl
private theorem leafVLo_6 : leafVLo 6 = ((3 : ℝ) / 16) := rfl
private theorem leafVLo_7 : leafVLo 7 = ((3 : ℝ) / 16) := rfl
private theorem leafVLo_8 : leafVLo 8 = ((1 : ℝ) / 8) := rfl
private theorem leafVLo_9 : leafVLo 9 = ((1 : ℝ) / 8) := rfl
private theorem leafVLo_10 : leafVLo 10 = (0 : ℝ) := rfl
private theorem leafVLo_11 : leafVLo 11 = ((1 : ℝ) / 8) := rfl
private theorem leafVLo_12 : leafVLo 12 = ((3 : ℝ) / 16) := rfl
private theorem leafVLo_13 : leafVLo 13 = ((1 : ℝ) / 8) := rfl
private theorem leafVLo_14 : leafVLo 14 = (0 : ℝ) := rfl
private theorem leafVLo_15 : leafVLo 15 = (0 : ℝ) := rfl
private theorem leafVLo_16 : leafVLo 16 = ((1 : ℝ) / 8) := rfl
private theorem leafVLo_17 : leafVLo 17 = (0 : ℝ) := rfl
private theorem leafVLo_18 : leafVLo 18 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_19 : leafVLo 19 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_20 : leafVLo 20 = ((9 : ℝ) / 32) := rfl
private theorem leafVLo_21 : leafVLo 21 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_22 : leafVLo 22 = ((9 : ℝ) / 32) := rfl
private theorem leafVLo_23 : leafVLo 23 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_24 : leafVLo 24 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_25 : leafVLo 25 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_26 : leafVLo 26 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_27 : leafVLo 27 = ((9 : ℝ) / 32) := rfl
private theorem leafVLo_28 : leafVLo 28 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_29 : leafVLo 29 = ((9 : ℝ) / 32) := rfl
private theorem leafVLo_30 : leafVLo 30 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_31 : leafVLo 31 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_32 : leafVLo 32 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_33 : leafVLo 33 = ((11 : ℝ) / 32) := rfl
private theorem leafVLo_34 : leafVLo 34 = ((23 : ℝ) / 64) := rfl
private theorem leafVLo_35 : leafVLo 35 = ((11 : ℝ) / 32) := rfl
private theorem leafVLo_36 : leafVLo 36 = ((23 : ℝ) / 64) := rfl
private theorem leafVLo_37 : leafVLo 37 = ((11 : ℝ) / 32) := rfl
private theorem leafVLo_38 : leafVLo 38 = ((45 : ℝ) / 128) := rfl
private theorem leafVLo_39 : leafVLo 39 = ((23 : ℝ) / 64) := rfl
private theorem leafVLo_40 : leafVLo 40 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_41 : leafVLo 41 = ((9 : ℝ) / 32) := rfl
private theorem leafVLo_42 : leafVLo 42 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_43 : leafVLo 43 = ((9 : ℝ) / 32) := rfl
private theorem leafVLo_44 : leafVLo 44 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_45 : leafVLo 45 = ((9 : ℝ) / 32) := rfl
private theorem leafVLo_46 : leafVLo 46 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_47 : leafVLo 47 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_48 : leafVLo 48 = ((9 : ℝ) / 32) := rfl
private theorem leafVLo_49 : leafVLo 49 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_50 : leafVLo 50 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_51 : leafVLo 51 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_52 : leafVLo 52 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_53 : leafVLo 53 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_54 : leafVLo 54 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_55 : leafVLo 55 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_56 : leafVLo 56 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_57 : leafVLo 57 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_58 : leafVLo 58 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_59 : leafVLo 59 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_60 : leafVLo 60 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_61 : leafVLo 61 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_62 : leafVLo 62 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_63 : leafVLo 63 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_64 : leafVLo 64 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_65 : leafVLo 65 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_66 : leafVLo 66 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_67 : leafVLo 67 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_68 : leafVLo 68 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_69 : leafVLo 69 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_70 : leafVLo 70 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_71 : leafVLo 71 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_72 : leafVLo 72 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_73 : leafVLo 73 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_74 : leafVLo 74 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_75 : leafVLo 75 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_76 : leafVLo 76 = ((15 : ℝ) / 32) := rfl
private theorem leafVLo_77 : leafVLo 77 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_78 : leafVLo 78 = (0 : ℝ) := rfl
private theorem leafVLo_79 : leafVLo 79 = (0 : ℝ) := rfl
private theorem leafVLo_80 : leafVLo 80 = (0 : ℝ) := rfl
private theorem leafVLo_81 : leafVLo 81 = (0 : ℝ) := rfl
private theorem leafVLo_82 : leafVLo 82 = (0 : ℝ) := rfl
private theorem leafVLo_83 : leafVLo 83 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_84 : leafVLo 84 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_85 : leafVLo 85 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_86 : leafVLo 86 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_87 : leafVLo 87 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_88 : leafVLo 88 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_89 : leafVLo 89 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_90 : leafVLo 90 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_91 : leafVLo 91 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_92 : leafVLo 92 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_93 : leafVLo 93 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_94 : leafVLo 94 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_95 : leafVLo 95 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_96 : leafVLo 96 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_97 : leafVLo 97 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_98 : leafVLo 98 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_99 : leafVLo 99 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_100 : leafVLo 100 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_101 : leafVLo 101 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_102 : leafVLo 102 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_103 : leafVLo 103 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_104 : leafVLo 104 = ((9 : ℝ) / 32) := rfl
private theorem leafVLo_105 : leafVLo 105 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_106 : leafVLo 106 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_107 : leafVLo 107 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_108 : leafVLo 108 = ((9 : ℝ) / 32) := rfl
private theorem leafVLo_109 : leafVLo 109 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_110 : leafVLo 110 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_111 : leafVLo 111 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_112 : leafVLo 112 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_113 : leafVLo 113 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_114 : leafVLo 114 = (0 : ℝ) := rfl
private theorem leafVLo_115 : leafVLo 115 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_116 : leafVLo 116 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_117 : leafVLo 117 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_118 : leafVLo 118 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_119 : leafVLo 119 = ((11 : ℝ) / 32) := rfl
private theorem leafVLo_120 : leafVLo 120 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_121 : leafVLo 121 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_122 : leafVLo 122 = ((11 : ℝ) / 32) := rfl
private theorem leafVLo_123 : leafVLo 123 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_124 : leafVLo 124 = ((11 : ℝ) / 32) := rfl
private theorem leafVLo_125 : leafVLo 125 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_126 : leafVLo 126 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_127 : leafVLo 127 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_128 : leafVLo 128 = ((11 : ℝ) / 32) := rfl
private theorem leafVLo_129 : leafVLo 129 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_130 : leafVLo 130 = ((11 : ℝ) / 32) := rfl
private theorem leafVLo_131 : leafVLo 131 = ((23 : ℝ) / 64) := rfl
private theorem leafVLo_132 : leafVLo 132 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_133 : leafVLo 133 = ((11 : ℝ) / 32) := rfl
private theorem leafVLo_134 : leafVLo 134 = ((23 : ℝ) / 64) := rfl
private theorem leafVLo_135 : leafVLo 135 = ((11 : ℝ) / 32) := rfl
private theorem leafVLo_136 : leafVLo 136 = ((23 : ℝ) / 64) := rfl
private theorem leafVLo_137 : leafVLo 137 = ((5 : ℝ) / 16) := rfl
private theorem leafVLo_138 : leafVLo 138 = ((11 : ℝ) / 32) := rfl
private theorem leafVLo_139 : leafVLo 139 = ((23 : ℝ) / 64) := rfl
private theorem leafVLo_140 : leafVLo 140 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_141 : leafVLo 141 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_142 : leafVLo 142 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_143 : leafVLo 143 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_144 : leafVLo 144 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_145 : leafVLo 145 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_146 : leafVLo 146 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_147 : leafVLo 147 = ((7 : ℝ) / 16) := rfl
private theorem leafVLo_148 : leafVLo 148 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_149 : leafVLo 149 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_150 : leafVLo 150 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_151 : leafVLo 151 = (0 : ℝ) := rfl
private theorem leafVLo_152 : leafVLo 152 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_153 : leafVLo 153 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_154 : leafVLo 154 = (0 : ℝ) := rfl
private theorem leafVLo_155 : leafVLo 155 = ((1 : ℝ) / 4) := rfl
private theorem leafVLo_156 : leafVLo 156 = ((3 : ℝ) / 8) := rfl
private theorem leafVLo_157 : leafVLo 157 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_158 : leafVLo 158 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_159 : leafVLo 159 = ((7 : ℝ) / 8) := rfl
private theorem leafVLo_160 : leafVLo 160 = ((7 : ℝ) / 8) := rfl
private theorem leafVLo_161 : leafVLo 161 = ((7 : ℝ) / 8) := rfl
private theorem leafVLo_162 : leafVLo 162 = ((7 : ℝ) / 8) := rfl
private theorem leafVLo_163 : leafVLo 163 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_164 : leafVLo 164 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_165 : leafVLo 165 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_166 : leafVLo 166 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_167 : leafVLo 167 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_168 : leafVLo 168 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_169 : leafVLo 169 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_170 : leafVLo 170 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_171 : leafVLo 171 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_172 : leafVLo 172 = ((33 : ℝ) / 64) := rfl
private theorem leafVLo_173 : leafVLo 173 = ((17 : ℝ) / 32) := rfl
private theorem leafVLo_174 : leafVLo 174 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_175 : leafVLo 175 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_176 : leafVLo 176 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_177 : leafVLo 177 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_178 : leafVLo 178 = ((17 : ℝ) / 32) := rfl
private theorem leafVLo_179 : leafVLo 179 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_180 : leafVLo 180 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_181 : leafVLo 181 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_182 : leafVLo 182 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_183 : leafVLo 183 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_184 : leafVLo 184 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_185 : leafVLo 185 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_186 : leafVLo 186 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_187 : leafVLo 187 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_188 : leafVLo 188 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_189 : leafVLo 189 = ((11 : ℝ) / 16) := rfl
private theorem leafVLo_190 : leafVLo 190 = ((11 : ℝ) / 16) := rfl
private theorem leafVLo_191 : leafVLo 191 = ((23 : ℝ) / 32) := rfl
private theorem leafVLo_192 : leafVLo 192 = ((23 : ℝ) / 32) := rfl
private theorem leafVLo_193 : leafVLo 193 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_194 : leafVLo 194 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_195 : leafVLo 195 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_196 : leafVLo 196 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_197 : leafVLo 197 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_198 : leafVLo 198 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_199 : leafVLo 199 = ((17 : ℝ) / 32) := rfl
private theorem leafVLo_200 : leafVLo 200 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_201 : leafVLo 201 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_202 : leafVLo 202 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_203 : leafVLo 203 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_204 : leafVLo 204 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_205 : leafVLo 205 = ((17 : ℝ) / 32) := rfl
private theorem leafVLo_206 : leafVLo 206 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_207 : leafVLo 207 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_208 : leafVLo 208 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_209 : leafVLo 209 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_210 : leafVLo 210 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_211 : leafVLo 211 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_212 : leafVLo 212 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_213 : leafVLo 213 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_214 : leafVLo 214 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_215 : leafVLo 215 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_216 : leafVLo 216 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_217 : leafVLo 217 = ((11 : ℝ) / 16) := rfl
private theorem leafVLo_218 : leafVLo 218 = ((11 : ℝ) / 16) := rfl
private theorem leafVLo_219 : leafVLo 219 = ((23 : ℝ) / 32) := rfl
private theorem leafVLo_220 : leafVLo 220 = ((23 : ℝ) / 32) := rfl
private theorem leafVLo_221 : leafVLo 221 = ((23 : ℝ) / 32) := rfl
private theorem leafVLo_222 : leafVLo 222 = ((11 : ℝ) / 16) := rfl
private theorem leafVLo_223 : leafVLo 223 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_224 : leafVLo 224 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_225 : leafVLo 225 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_226 : leafVLo 226 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_227 : leafVLo 227 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_228 : leafVLo 228 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_229 : leafVLo 229 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_230 : leafVLo 230 = ((17 : ℝ) / 32) := rfl
private theorem leafVLo_231 : leafVLo 231 = ((17 : ℝ) / 32) := rfl
private theorem leafVLo_232 : leafVLo 232 = ((35 : ℝ) / 64) := rfl
private theorem leafVLo_233 : leafVLo 233 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_234 : leafVLo 234 = ((17 : ℝ) / 32) := rfl
private theorem leafVLo_235 : leafVLo 235 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_236 : leafVLo 236 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_237 : leafVLo 237 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_238 : leafVLo 238 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_239 : leafVLo 239 = ((37 : ℝ) / 64) := rfl
private theorem leafVLo_240 : leafVLo 240 = ((19 : ℝ) / 32) := rfl
private theorem leafVLo_241 : leafVLo 241 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_242 : leafVLo 242 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_243 : leafVLo 243 = ((19 : ℝ) / 32) := rfl
private theorem leafVLo_244 : leafVLo 244 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_245 : leafVLo 245 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_246 : leafVLo 246 = ((19 : ℝ) / 32) := rfl
private theorem leafVLo_247 : leafVLo 247 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_248 : leafVLo 248 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_249 : leafVLo 249 = ((19 : ℝ) / 32) := rfl
private theorem leafVLo_250 : leafVLo 250 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_251 : leafVLo 251 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_252 : leafVLo 252 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_253 : leafVLo 253 = ((11 : ℝ) / 16) := rfl
private theorem leafVLo_254 : leafVLo 254 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_255 : leafVLo 255 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_256 : leafVLo 256 = ((11 : ℝ) / 16) := rfl
private theorem leafVLo_257 : leafVLo 257 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_258 : leafVLo 258 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_259 : leafVLo 259 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_260 : leafVLo 260 = ((11 : ℝ) / 16) := rfl
private theorem leafVLo_261 : leafVLo 261 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_262 : leafVLo 262 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_263 : leafVLo 263 = ((1 : ℝ) / 2) := rfl
private theorem leafVLo_264 : leafVLo 264 = ((9 : ℝ) / 16) := rfl
private theorem leafVLo_265 : leafVLo 265 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_266 : leafVLo 266 = ((11 : ℝ) / 16) := rfl
private theorem leafVLo_267 : leafVLo 267 = ((5 : ℝ) / 8) := rfl
private theorem leafVLo_268 : leafVLo 268 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_269 : leafVLo 269 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_270 : leafVLo 270 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_271 : leafVLo 271 = ((3 : ℝ) / 4) := rfl
private theorem leafVLo_272 : leafVLo 272 = ((7 : ℝ) / 8) := rfl

noncomputable def leafVHi_b0 : Nat → ℝ
  | 0 => ((1 : ℝ) / 8)
  | 1 => ((3 : ℝ) / 16)
  | 2 => ((3 : ℝ) / 16)
  | 3 => ((7 : ℝ) / 32)
  | 4 => ((1 : ℝ) / 4)
  | 5 => ((1 : ℝ) / 4)
  | 6 => ((1 : ℝ) / 4)
  | 7 => ((1 : ℝ) / 4)
  | 8 => ((1 : ℝ) / 4)
  | 9 => ((1 : ℝ) / 4)
  | 10 => ((1 : ℝ) / 8)
  | 11 => ((3 : ℝ) / 16)
  | 12 => ((1 : ℝ) / 4)
  | 13 => ((1 : ℝ) / 4)
  | 14 => ((1 : ℝ) / 4)
  | 15 => ((1 : ℝ) / 8)
  | _ => 0

noncomputable def leafVHi_b1 : Nat → ℝ
  | 0 => ((1 : ℝ) / 4)
  | 1 => ((1 : ℝ) / 4)
  | 2 => ((9 : ℝ) / 32)
  | 3 => ((9 : ℝ) / 32)
  | 4 => ((5 : ℝ) / 16)
  | 5 => ((9 : ℝ) / 32)
  | 6 => ((5 : ℝ) / 16)
  | 7 => ((9 : ℝ) / 32)
  | 8 => ((9 : ℝ) / 32)
  | 9 => ((9 : ℝ) / 32)
  | 10 => ((9 : ℝ) / 32)
  | 11 => ((5 : ℝ) / 16)
  | 12 => ((9 : ℝ) / 32)
  | 13 => ((5 : ℝ) / 16)
  | 14 => ((3 : ℝ) / 8)
  | 15 => ((3 : ℝ) / 8)
  | _ => 0

noncomputable def leafVHi_b2 : Nat → ℝ
  | 0 => ((11 : ℝ) / 32)
  | 1 => ((23 : ℝ) / 64)
  | 2 => ((3 : ℝ) / 8)
  | 3 => ((23 : ℝ) / 64)
  | 4 => ((3 : ℝ) / 8)
  | 5 => ((45 : ℝ) / 128)
  | 6 => ((23 : ℝ) / 64)
  | 7 => ((3 : ℝ) / 8)
  | 8 => ((9 : ℝ) / 32)
  | 9 => ((5 : ℝ) / 16)
  | 10 => ((9 : ℝ) / 32)
  | 11 => ((5 : ℝ) / 16)
  | 12 => ((9 : ℝ) / 32)
  | 13 => ((5 : ℝ) / 16)
  | 14 => ((3 : ℝ) / 8)
  | 15 => ((9 : ℝ) / 32)
  | _ => 0

noncomputable def leafVHi_b3 : Nat → ℝ
  | 0 => ((5 : ℝ) / 16)
  | 1 => ((3 : ℝ) / 8)
  | 2 => ((5 : ℝ) / 16)
  | 3 => ((3 : ℝ) / 8)
  | 4 => ((7 : ℝ) / 16)
  | 5 => ((1 : ℝ) / 2)
  | 6 => ((1 : ℝ) / 2)
  | 7 => ((3 : ℝ) / 8)
  | 8 => ((3 : ℝ) / 8)
  | 9 => ((3 : ℝ) / 8)
  | 10 => ((3 : ℝ) / 8)
  | 11 => ((3 : ℝ) / 8)
  | 12 => ((1 : ℝ) / 2)
  | 13 => ((7 : ℝ) / 16)
  | 14 => ((1 : ℝ) / 2)
  | 15 => ((1 : ℝ) / 2)
  | _ => 0

noncomputable def leafVHi_b4 : Nat → ℝ
  | 0 => ((3 : ℝ) / 8)
  | 1 => ((3 : ℝ) / 8)
  | 2 => ((7 : ℝ) / 16)
  | 3 => ((1 : ℝ) / 2)
  | 4 => ((3 : ℝ) / 8)
  | 5 => ((7 : ℝ) / 16)
  | 6 => ((1 : ℝ) / 2)
  | 7 => ((3 : ℝ) / 8)
  | 8 => ((7 : ℝ) / 16)
  | 9 => ((1 : ℝ) / 2)
  | 10 => ((7 : ℝ) / 16)
  | 11 => ((15 : ℝ) / 32)
  | 12 => ((1 : ℝ) / 2)
  | 13 => ((1 : ℝ) / 2)
  | 14 => ((1 : ℝ) / 4)
  | 15 => ((1 : ℝ) / 4)
  | _ => 0

noncomputable def leafVHi_b5 : Nat → ℝ
  | 0 => ((1 : ℝ) / 4)
  | 1 => ((1 : ℝ) / 4)
  | 2 => ((1 : ℝ) / 4)
  | 3 => ((3 : ℝ) / 8)
  | 4 => ((3 : ℝ) / 8)
  | 5 => ((5 : ℝ) / 16)
  | 6 => ((5 : ℝ) / 16)
  | 7 => ((3 : ℝ) / 8)
  | 8 => ((7 : ℝ) / 16)
  | 9 => ((1 : ℝ) / 2)
  | 10 => ((1 : ℝ) / 2)
  | 11 => ((3 : ℝ) / 8)
  | 12 => ((3 : ℝ) / 8)
  | 13 => ((5 : ℝ) / 16)
  | 14 => ((3 : ℝ) / 8)
  | 15 => ((1 : ℝ) / 2)
  | _ => 0

noncomputable def leafVHi_b6 : Nat → ℝ
  | 0 => ((1 : ℝ) / 2)
  | 1 => ((1 : ℝ) / 2)
  | 2 => ((1 : ℝ) / 2)
  | 3 => ((1 : ℝ) / 2)
  | 4 => ((3 : ℝ) / 8)
  | 5 => ((5 : ℝ) / 16)
  | 6 => ((3 : ℝ) / 8)
  | 7 => ((9 : ℝ) / 32)
  | 8 => ((5 : ℝ) / 16)
  | 9 => ((5 : ℝ) / 16)
  | 10 => ((3 : ℝ) / 8)
  | 11 => ((9 : ℝ) / 32)
  | 12 => ((5 : ℝ) / 16)
  | 13 => ((3 : ℝ) / 8)
  | 14 => ((7 : ℝ) / 16)
  | 15 => ((1 : ℝ) / 2)
  | _ => 0

noncomputable def leafVHi_b7 : Nat → ℝ
  | 0 => ((3 : ℝ) / 8)
  | 1 => ((1 : ℝ) / 2)
  | 2 => ((1 : ℝ) / 4)
  | 3 => ((3 : ℝ) / 8)
  | 4 => ((1 : ℝ) / 2)
  | 5 => ((5 : ℝ) / 16)
  | 6 => ((11 : ℝ) / 32)
  | 7 => ((3 : ℝ) / 8)
  | 8 => ((5 : ℝ) / 16)
  | 9 => ((11 : ℝ) / 32)
  | 10 => ((3 : ℝ) / 8)
  | 11 => ((11 : ℝ) / 32)
  | 12 => ((3 : ℝ) / 8)
  | 13 => ((3 : ℝ) / 8)
  | 14 => ((5 : ℝ) / 16)
  | 15 => ((11 : ℝ) / 32)
  | _ => 0

noncomputable def leafVHi_b8 : Nat → ℝ
  | 0 => ((3 : ℝ) / 8)
  | 1 => ((11 : ℝ) / 32)
  | 2 => ((23 : ℝ) / 64)
  | 3 => ((3 : ℝ) / 8)
  | 4 => ((11 : ℝ) / 32)
  | 5 => ((23 : ℝ) / 64)
  | 6 => ((3 : ℝ) / 8)
  | 7 => ((23 : ℝ) / 64)
  | 8 => ((3 : ℝ) / 8)
  | 9 => ((11 : ℝ) / 32)
  | 10 => ((23 : ℝ) / 64)
  | 11 => ((3 : ℝ) / 8)
  | 12 => ((1 : ℝ) / 2)
  | 13 => ((7 : ℝ) / 16)
  | 14 => ((7 : ℝ) / 16)
  | 15 => ((7 : ℝ) / 16)
  | _ => 0

noncomputable def leafVHi_b9 : Nat → ℝ
  | 0 => ((1 : ℝ) / 2)
  | 1 => ((1 : ℝ) / 2)
  | 2 => ((1 : ℝ) / 2)
  | 3 => ((1 : ℝ) / 2)
  | 4 => ((1 : ℝ) / 2)
  | 5 => ((3 : ℝ) / 8)
  | 6 => ((1 : ℝ) / 2)
  | 7 => ((1 : ℝ) / 4)
  | 8 => ((3 : ℝ) / 8)
  | 9 => ((1 : ℝ) / 2)
  | 10 => ((1 : ℝ) / 4)
  | 11 => ((3 : ℝ) / 8)
  | 12 => ((1 : ℝ) / 2)
  | 13 => ((3 : ℝ) / 4)
  | 14 => ((7 : ℝ) / 8)
  | 15 => (1 : ℝ)
  | _ => 0

noncomputable def leafVHi_b10 : Nat → ℝ
  | 0 => (1 : ℝ)
  | 1 => (1 : ℝ)
  | 2 => (1 : ℝ)
  | 3 => (1 : ℝ)
  | 4 => (1 : ℝ)
  | 5 => (1 : ℝ)
  | 6 => ((3 : ℝ) / 4)
  | 7 => ((5 : ℝ) / 8)
  | 8 => ((5 : ℝ) / 8)
  | 9 => ((9 : ℝ) / 16)
  | 10 => ((9 : ℝ) / 16)
  | 11 => ((33 : ℝ) / 64)
  | 12 => ((17 : ℝ) / 32)
  | 13 => ((9 : ℝ) / 16)
  | 14 => ((5 : ℝ) / 8)
  | 15 => ((3 : ℝ) / 4)
  | _ => 0

noncomputable def leafVHi_b11 : Nat → ℝ
  | 0 => (1 : ℝ)
  | 1 => ((17 : ℝ) / 32)
  | 2 => ((9 : ℝ) / 16)
  | 3 => ((5 : ℝ) / 8)
  | 4 => ((9 : ℝ) / 16)
  | 5 => ((5 : ℝ) / 8)
  | 6 => ((9 : ℝ) / 16)
  | 7 => ((5 : ℝ) / 8)
  | 8 => ((3 : ℝ) / 4)
  | 9 => ((5 : ℝ) / 8)
  | 10 => ((5 : ℝ) / 8)
  | 11 => ((3 : ℝ) / 4)
  | 12 => ((11 : ℝ) / 16)
  | 13 => ((3 : ℝ) / 4)
  | 14 => ((23 : ℝ) / 32)
  | 15 => ((3 : ℝ) / 4)
  | _ => 0

noncomputable def leafVHi_b12 : Nat → ℝ
  | 0 => ((3 : ℝ) / 4)
  | 1 => ((3 : ℝ) / 4)
  | 2 => ((3 : ℝ) / 4)
  | 3 => ((3 : ℝ) / 4)
  | 4 => ((5 : ℝ) / 8)
  | 5 => ((5 : ℝ) / 8)
  | 6 => ((17 : ℝ) / 32)
  | 7 => ((9 : ℝ) / 16)
  | 8 => ((5 : ℝ) / 8)
  | 9 => ((3 : ℝ) / 4)
  | 10 => (1 : ℝ)
  | 11 => (1 : ℝ)
  | 12 => ((17 : ℝ) / 32)
  | 13 => ((9 : ℝ) / 16)
  | 14 => ((5 : ℝ) / 8)
  | 15 => ((5 : ℝ) / 8)
  | _ => 0

noncomputable def leafVHi_b13 : Nat → ℝ
  | 0 => ((5 : ℝ) / 8)
  | 1 => ((3 : ℝ) / 4)
  | 2 => ((3 : ℝ) / 4)
  | 3 => ((5 : ℝ) / 8)
  | 4 => ((5 : ℝ) / 8)
  | 5 => ((5 : ℝ) / 8)
  | 6 => ((5 : ℝ) / 8)
  | 7 => ((3 : ℝ) / 4)
  | 8 => ((11 : ℝ) / 16)
  | 9 => ((3 : ℝ) / 4)
  | 10 => ((23 : ℝ) / 32)
  | 11 => ((3 : ℝ) / 4)
  | 12 => ((3 : ℝ) / 4)
  | 13 => ((3 : ℝ) / 4)
  | 14 => ((3 : ℝ) / 4)
  | 15 => ((3 : ℝ) / 4)
  | _ => 0

noncomputable def leafVHi_b14 : Nat → ℝ
  | 0 => ((3 : ℝ) / 4)
  | 1 => (1 : ℝ)
  | 2 => (1 : ℝ)
  | 3 => (1 : ℝ)
  | 4 => (1 : ℝ)
  | 5 => ((17 : ℝ) / 32)
  | 6 => ((9 : ℝ) / 16)
  | 7 => ((35 : ℝ) / 64)
  | 8 => ((9 : ℝ) / 16)
  | 9 => ((17 : ℝ) / 32)
  | 10 => ((9 : ℝ) / 16)
  | 11 => ((9 : ℝ) / 16)
  | 12 => ((5 : ℝ) / 8)
  | 13 => ((5 : ℝ) / 8)
  | 14 => ((37 : ℝ) / 64)
  | 15 => ((19 : ℝ) / 32)
  | _ => 0

noncomputable def leafVHi_b15 : Nat → ℝ
  | 0 => ((5 : ℝ) / 8)
  | 1 => ((9 : ℝ) / 16)
  | 2 => ((19 : ℝ) / 32)
  | 3 => ((5 : ℝ) / 8)
  | 4 => ((9 : ℝ) / 16)
  | 5 => ((19 : ℝ) / 32)
  | 6 => ((5 : ℝ) / 8)
  | 7 => ((9 : ℝ) / 16)
  | 8 => ((19 : ℝ) / 32)
  | 9 => ((5 : ℝ) / 8)
  | 10 => ((5 : ℝ) / 8)
  | 11 => ((3 : ℝ) / 4)
  | 12 => ((11 : ℝ) / 16)
  | 13 => ((3 : ℝ) / 4)
  | 14 => ((5 : ℝ) / 8)
  | 15 => ((11 : ℝ) / 16)
  | _ => 0

noncomputable def leafVHi_b16 : Nat → ℝ
  | 0 => ((3 : ℝ) / 4)
  | 1 => ((9 : ℝ) / 16)
  | 2 => ((5 : ℝ) / 8)
  | 3 => ((11 : ℝ) / 16)
  | 4 => ((3 : ℝ) / 4)
  | 5 => ((9 : ℝ) / 16)
  | 6 => ((5 : ℝ) / 8)
  | 7 => ((9 : ℝ) / 16)
  | 8 => ((5 : ℝ) / 8)
  | 9 => ((11 : ℝ) / 16)
  | 10 => ((3 : ℝ) / 4)
  | 11 => ((3 : ℝ) / 4)
  | 12 => (1 : ℝ)
  | 13 => (1 : ℝ)
  | 14 => ((7 : ℝ) / 8)
  | 15 => ((7 : ℝ) / 8)
  | _ => 0

noncomputable def leafVHi_b17 : Nat → ℝ
  | 0 => (1 : ℝ)
  | _ => 0

noncomputable def leafVHi (i : Nat) : ℝ :=
  match i / 16 with
  | 0 => leafVHi_b0 (i % 16)
  | 1 => leafVHi_b1 (i % 16)
  | 2 => leafVHi_b2 (i % 16)
  | 3 => leafVHi_b3 (i % 16)
  | 4 => leafVHi_b4 (i % 16)
  | 5 => leafVHi_b5 (i % 16)
  | 6 => leafVHi_b6 (i % 16)
  | 7 => leafVHi_b7 (i % 16)
  | 8 => leafVHi_b8 (i % 16)
  | 9 => leafVHi_b9 (i % 16)
  | 10 => leafVHi_b10 (i % 16)
  | 11 => leafVHi_b11 (i % 16)
  | 12 => leafVHi_b12 (i % 16)
  | 13 => leafVHi_b13 (i % 16)
  | 14 => leafVHi_b14 (i % 16)
  | 15 => leafVHi_b15 (i % 16)
  | 16 => leafVHi_b16 (i % 16)
  | 17 => leafVHi_b17 (i % 16)
  | _ => 0

private theorem leafVHi_0 : leafVHi 0 = ((1 : ℝ) / 8) := rfl
private theorem leafVHi_1 : leafVHi 1 = ((3 : ℝ) / 16) := rfl
private theorem leafVHi_2 : leafVHi 2 = ((3 : ℝ) / 16) := rfl
private theorem leafVHi_3 : leafVHi 3 = ((7 : ℝ) / 32) := rfl
private theorem leafVHi_4 : leafVHi 4 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_5 : leafVHi 5 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_6 : leafVHi 6 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_7 : leafVHi 7 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_8 : leafVHi 8 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_9 : leafVHi 9 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_10 : leafVHi 10 = ((1 : ℝ) / 8) := rfl
private theorem leafVHi_11 : leafVHi 11 = ((3 : ℝ) / 16) := rfl
private theorem leafVHi_12 : leafVHi 12 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_13 : leafVHi 13 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_14 : leafVHi 14 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_15 : leafVHi 15 = ((1 : ℝ) / 8) := rfl
private theorem leafVHi_16 : leafVHi 16 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_17 : leafVHi 17 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_18 : leafVHi 18 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_19 : leafVHi 19 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_20 : leafVHi 20 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_21 : leafVHi 21 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_22 : leafVHi 22 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_23 : leafVHi 23 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_24 : leafVHi 24 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_25 : leafVHi 25 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_26 : leafVHi 26 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_27 : leafVHi 27 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_28 : leafVHi 28 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_29 : leafVHi 29 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_30 : leafVHi 30 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_31 : leafVHi 31 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_32 : leafVHi 32 = ((11 : ℝ) / 32) := rfl
private theorem leafVHi_33 : leafVHi 33 = ((23 : ℝ) / 64) := rfl
private theorem leafVHi_34 : leafVHi 34 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_35 : leafVHi 35 = ((23 : ℝ) / 64) := rfl
private theorem leafVHi_36 : leafVHi 36 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_37 : leafVHi 37 = ((45 : ℝ) / 128) := rfl
private theorem leafVHi_38 : leafVHi 38 = ((23 : ℝ) / 64) := rfl
private theorem leafVHi_39 : leafVHi 39 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_40 : leafVHi 40 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_41 : leafVHi 41 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_42 : leafVHi 42 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_43 : leafVHi 43 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_44 : leafVHi 44 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_45 : leafVHi 45 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_46 : leafVHi 46 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_47 : leafVHi 47 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_48 : leafVHi 48 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_49 : leafVHi 49 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_50 : leafVHi 50 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_51 : leafVHi 51 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_52 : leafVHi 52 = ((7 : ℝ) / 16) := rfl
private theorem leafVHi_53 : leafVHi 53 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_54 : leafVHi 54 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_55 : leafVHi 55 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_56 : leafVHi 56 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_57 : leafVHi 57 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_58 : leafVHi 58 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_59 : leafVHi 59 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_60 : leafVHi 60 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_61 : leafVHi 61 = ((7 : ℝ) / 16) := rfl
private theorem leafVHi_62 : leafVHi 62 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_63 : leafVHi 63 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_64 : leafVHi 64 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_65 : leafVHi 65 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_66 : leafVHi 66 = ((7 : ℝ) / 16) := rfl
private theorem leafVHi_67 : leafVHi 67 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_68 : leafVHi 68 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_69 : leafVHi 69 = ((7 : ℝ) / 16) := rfl
private theorem leafVHi_70 : leafVHi 70 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_71 : leafVHi 71 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_72 : leafVHi 72 = ((7 : ℝ) / 16) := rfl
private theorem leafVHi_73 : leafVHi 73 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_74 : leafVHi 74 = ((7 : ℝ) / 16) := rfl
private theorem leafVHi_75 : leafVHi 75 = ((15 : ℝ) / 32) := rfl
private theorem leafVHi_76 : leafVHi 76 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_77 : leafVHi 77 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_78 : leafVHi 78 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_79 : leafVHi 79 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_80 : leafVHi 80 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_81 : leafVHi 81 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_82 : leafVHi 82 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_83 : leafVHi 83 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_84 : leafVHi 84 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_85 : leafVHi 85 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_86 : leafVHi 86 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_87 : leafVHi 87 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_88 : leafVHi 88 = ((7 : ℝ) / 16) := rfl
private theorem leafVHi_89 : leafVHi 89 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_90 : leafVHi 90 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_91 : leafVHi 91 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_92 : leafVHi 92 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_93 : leafVHi 93 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_94 : leafVHi 94 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_95 : leafVHi 95 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_96 : leafVHi 96 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_97 : leafVHi 97 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_98 : leafVHi 98 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_99 : leafVHi 99 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_100 : leafVHi 100 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_101 : leafVHi 101 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_102 : leafVHi 102 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_103 : leafVHi 103 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_104 : leafVHi 104 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_105 : leafVHi 105 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_106 : leafVHi 106 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_107 : leafVHi 107 = ((9 : ℝ) / 32) := rfl
private theorem leafVHi_108 : leafVHi 108 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_109 : leafVHi 109 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_110 : leafVHi 110 = ((7 : ℝ) / 16) := rfl
private theorem leafVHi_111 : leafVHi 111 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_112 : leafVHi 112 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_113 : leafVHi 113 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_114 : leafVHi 114 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_115 : leafVHi 115 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_116 : leafVHi 116 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_117 : leafVHi 117 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_118 : leafVHi 118 = ((11 : ℝ) / 32) := rfl
private theorem leafVHi_119 : leafVHi 119 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_120 : leafVHi 120 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_121 : leafVHi 121 = ((11 : ℝ) / 32) := rfl
private theorem leafVHi_122 : leafVHi 122 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_123 : leafVHi 123 = ((11 : ℝ) / 32) := rfl
private theorem leafVHi_124 : leafVHi 124 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_125 : leafVHi 125 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_126 : leafVHi 126 = ((5 : ℝ) / 16) := rfl
private theorem leafVHi_127 : leafVHi 127 = ((11 : ℝ) / 32) := rfl
private theorem leafVHi_128 : leafVHi 128 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_129 : leafVHi 129 = ((11 : ℝ) / 32) := rfl
private theorem leafVHi_130 : leafVHi 130 = ((23 : ℝ) / 64) := rfl
private theorem leafVHi_131 : leafVHi 131 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_132 : leafVHi 132 = ((11 : ℝ) / 32) := rfl
private theorem leafVHi_133 : leafVHi 133 = ((23 : ℝ) / 64) := rfl
private theorem leafVHi_134 : leafVHi 134 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_135 : leafVHi 135 = ((23 : ℝ) / 64) := rfl
private theorem leafVHi_136 : leafVHi 136 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_137 : leafVHi 137 = ((11 : ℝ) / 32) := rfl
private theorem leafVHi_138 : leafVHi 138 = ((23 : ℝ) / 64) := rfl
private theorem leafVHi_139 : leafVHi 139 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_140 : leafVHi 140 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_141 : leafVHi 141 = ((7 : ℝ) / 16) := rfl
private theorem leafVHi_142 : leafVHi 142 = ((7 : ℝ) / 16) := rfl
private theorem leafVHi_143 : leafVHi 143 = ((7 : ℝ) / 16) := rfl
private theorem leafVHi_144 : leafVHi 144 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_145 : leafVHi 145 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_146 : leafVHi 146 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_147 : leafVHi 147 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_148 : leafVHi 148 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_149 : leafVHi 149 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_150 : leafVHi 150 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_151 : leafVHi 151 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_152 : leafVHi 152 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_153 : leafVHi 153 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_154 : leafVHi 154 = ((1 : ℝ) / 4) := rfl
private theorem leafVHi_155 : leafVHi 155 = ((3 : ℝ) / 8) := rfl
private theorem leafVHi_156 : leafVHi 156 = ((1 : ℝ) / 2) := rfl
private theorem leafVHi_157 : leafVHi 157 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_158 : leafVHi 158 = ((7 : ℝ) / 8) := rfl
private theorem leafVHi_159 : leafVHi 159 = (1 : ℝ) := rfl
private theorem leafVHi_160 : leafVHi 160 = (1 : ℝ) := rfl
private theorem leafVHi_161 : leafVHi 161 = (1 : ℝ) := rfl
private theorem leafVHi_162 : leafVHi 162 = (1 : ℝ) := rfl
private theorem leafVHi_163 : leafVHi 163 = (1 : ℝ) := rfl
private theorem leafVHi_164 : leafVHi 164 = (1 : ℝ) := rfl
private theorem leafVHi_165 : leafVHi 165 = (1 : ℝ) := rfl
private theorem leafVHi_166 : leafVHi 166 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_167 : leafVHi 167 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_168 : leafVHi 168 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_169 : leafVHi 169 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_170 : leafVHi 170 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_171 : leafVHi 171 = ((33 : ℝ) / 64) := rfl
private theorem leafVHi_172 : leafVHi 172 = ((17 : ℝ) / 32) := rfl
private theorem leafVHi_173 : leafVHi 173 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_174 : leafVHi 174 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_175 : leafVHi 175 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_176 : leafVHi 176 = (1 : ℝ) := rfl
private theorem leafVHi_177 : leafVHi 177 = ((17 : ℝ) / 32) := rfl
private theorem leafVHi_178 : leafVHi 178 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_179 : leafVHi 179 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_180 : leafVHi 180 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_181 : leafVHi 181 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_182 : leafVHi 182 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_183 : leafVHi 183 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_184 : leafVHi 184 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_185 : leafVHi 185 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_186 : leafVHi 186 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_187 : leafVHi 187 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_188 : leafVHi 188 = ((11 : ℝ) / 16) := rfl
private theorem leafVHi_189 : leafVHi 189 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_190 : leafVHi 190 = ((23 : ℝ) / 32) := rfl
private theorem leafVHi_191 : leafVHi 191 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_192 : leafVHi 192 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_193 : leafVHi 193 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_194 : leafVHi 194 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_195 : leafVHi 195 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_196 : leafVHi 196 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_197 : leafVHi 197 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_198 : leafVHi 198 = ((17 : ℝ) / 32) := rfl
private theorem leafVHi_199 : leafVHi 199 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_200 : leafVHi 200 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_201 : leafVHi 201 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_202 : leafVHi 202 = (1 : ℝ) := rfl
private theorem leafVHi_203 : leafVHi 203 = (1 : ℝ) := rfl
private theorem leafVHi_204 : leafVHi 204 = ((17 : ℝ) / 32) := rfl
private theorem leafVHi_205 : leafVHi 205 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_206 : leafVHi 206 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_207 : leafVHi 207 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_208 : leafVHi 208 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_209 : leafVHi 209 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_210 : leafVHi 210 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_211 : leafVHi 211 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_212 : leafVHi 212 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_213 : leafVHi 213 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_214 : leafVHi 214 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_215 : leafVHi 215 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_216 : leafVHi 216 = ((11 : ℝ) / 16) := rfl
private theorem leafVHi_217 : leafVHi 217 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_218 : leafVHi 218 = ((23 : ℝ) / 32) := rfl
private theorem leafVHi_219 : leafVHi 219 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_220 : leafVHi 220 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_221 : leafVHi 221 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_222 : leafVHi 222 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_223 : leafVHi 223 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_224 : leafVHi 224 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_225 : leafVHi 225 = (1 : ℝ) := rfl
private theorem leafVHi_226 : leafVHi 226 = (1 : ℝ) := rfl
private theorem leafVHi_227 : leafVHi 227 = (1 : ℝ) := rfl
private theorem leafVHi_228 : leafVHi 228 = (1 : ℝ) := rfl
private theorem leafVHi_229 : leafVHi 229 = ((17 : ℝ) / 32) := rfl
private theorem leafVHi_230 : leafVHi 230 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_231 : leafVHi 231 = ((35 : ℝ) / 64) := rfl
private theorem leafVHi_232 : leafVHi 232 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_233 : leafVHi 233 = ((17 : ℝ) / 32) := rfl
private theorem leafVHi_234 : leafVHi 234 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_235 : leafVHi 235 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_236 : leafVHi 236 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_237 : leafVHi 237 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_238 : leafVHi 238 = ((37 : ℝ) / 64) := rfl
private theorem leafVHi_239 : leafVHi 239 = ((19 : ℝ) / 32) := rfl
private theorem leafVHi_240 : leafVHi 240 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_241 : leafVHi 241 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_242 : leafVHi 242 = ((19 : ℝ) / 32) := rfl
private theorem leafVHi_243 : leafVHi 243 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_244 : leafVHi 244 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_245 : leafVHi 245 = ((19 : ℝ) / 32) := rfl
private theorem leafVHi_246 : leafVHi 246 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_247 : leafVHi 247 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_248 : leafVHi 248 = ((19 : ℝ) / 32) := rfl
private theorem leafVHi_249 : leafVHi 249 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_250 : leafVHi 250 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_251 : leafVHi 251 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_252 : leafVHi 252 = ((11 : ℝ) / 16) := rfl
private theorem leafVHi_253 : leafVHi 253 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_254 : leafVHi 254 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_255 : leafVHi 255 = ((11 : ℝ) / 16) := rfl
private theorem leafVHi_256 : leafVHi 256 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_257 : leafVHi 257 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_258 : leafVHi 258 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_259 : leafVHi 259 = ((11 : ℝ) / 16) := rfl
private theorem leafVHi_260 : leafVHi 260 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_261 : leafVHi 261 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_262 : leafVHi 262 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_263 : leafVHi 263 = ((9 : ℝ) / 16) := rfl
private theorem leafVHi_264 : leafVHi 264 = ((5 : ℝ) / 8) := rfl
private theorem leafVHi_265 : leafVHi 265 = ((11 : ℝ) / 16) := rfl
private theorem leafVHi_266 : leafVHi 266 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_267 : leafVHi 267 = ((3 : ℝ) / 4) := rfl
private theorem leafVHi_268 : leafVHi 268 = (1 : ℝ) := rfl
private theorem leafVHi_269 : leafVHi 269 = (1 : ℝ) := rfl
private theorem leafVHi_270 : leafVHi 270 = ((7 : ℝ) / 8) := rfl
private theorem leafVHi_271 : leafVHi 271 = ((7 : ℝ) / 8) := rfl
private theorem leafVHi_272 : leafVHi 272 = (1 : ℝ) := rfl

private theorem cover_slab_00 {v p1 p2 : ℝ} (hva : (0 : ℝ) ≤ v) (hvb : v ≤ ((1 : ℝ) / 8))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        refine ⟨0, by omega, ?_, ?_, ?_⟩
        · rw [leafVLo_0]; linarith
        · rw [leafVHi_0]; linarith
        · rw [InTri2D, leafEdges_0]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        refine ⟨10, by omega, ?_, ?_, ?_⟩
        · rw [leafVLo_10]; linarith
        · rw [leafVHi_10]; linarith
        · rw [InTri2D, leafEdges_10]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨14, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_14]; linarith
          · rw [leafVHi_14]; linarith
          · rw [InTri2D, leafEdges_14]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨15, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_15]; linarith
          · rw [leafVHi_15]; linarith
          · rw [InTri2D, leafEdges_15]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        refine ⟨17, by omega, ?_, ?_, ?_⟩
        · rw [leafVLo_17]; linarith
        · rw [leafVHi_17]; linarith
        · rw [InTri2D, leafEdges_17]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (3 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (12 : ℝ) * p1 + (28 : ℝ) * p2 + (-9 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨78, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_78]; linarith
          · rw [leafVHi_78]; linarith
          · rw [InTri2D, leafEdges_78]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨79, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_79]; linarith
          · rw [leafVHi_79]; linarith
          · rw [InTri2D, leafEdges_79]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨80, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_80]; linarith
          · rw [leafVHi_80]; linarith
          · rw [InTri2D, leafEdges_80]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨81, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_81]; linarith
          · rw [leafVHi_81]; linarith
          · rw [InTri2D, leafEdges_81]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨82, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_82]; linarith
          · rw [leafVHi_82]; linarith
          · rw [InTri2D, leafEdges_82]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨114, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_114]; linarith
          · rw [leafVHi_114]; linarith
          · rw [InTri2D, leafEdges_114]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨151, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_151]; linarith
          · rw [leafVHi_151]; linarith
          · rw [InTri2D, leafEdges_151]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨154, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_154]; linarith
          · rw [leafVHi_154]; linarith
          · rw [InTri2D, leafEdges_154]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_01 {v p1 p2 : ℝ} (hva : ((1 : ℝ) / 8) ≤ v) (hvb : v ≤ ((3 : ℝ) / 16))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨1, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_1]; linarith
          · rw [leafVHi_1]; linarith
          · rw [InTri2D, leafEdges_1]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨2, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_2]; linarith
          · rw [leafVHi_2]; linarith
          · rw [InTri2D, leafEdges_2]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨8, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_8]; linarith
          · rw [leafVHi_8]; linarith
          · rw [InTri2D, leafEdges_8]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨9, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_9]; linarith
          · rw [leafVHi_9]; linarith
          · rw [InTri2D, leafEdges_9]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨11, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_11]; linarith
          · rw [leafVHi_11]; linarith
          · rw [InTri2D, leafEdges_11]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨13, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_13]; linarith
          · rw [leafVHi_13]; linarith
          · rw [InTri2D, leafEdges_13]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨14, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_14]; linarith
          · rw [leafVHi_14]; linarith
          · rw [InTri2D, leafEdges_14]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨78, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_78]; linarith
          · rw [leafVHi_78]; linarith
          · rw [InTri2D, leafEdges_78]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨16, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_16]; linarith
          · rw [leafVHi_16]; linarith
          · rw [InTri2D, leafEdges_16]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨17, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_17]; linarith
          · rw [leafVHi_17]; linarith
          · rw [InTri2D, leafEdges_17]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (12 : ℝ) * p1 + (28 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨79, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_79]; linarith
            · rw [leafVHi_79]; linarith
            · rw [InTri2D, leafEdges_79]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨80, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_80]; linarith
            · rw [leafVHi_80]; linarith
            · rw [InTri2D, leafEdges_80]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (1 : ℝ) * p1 + (3 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨81, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_81]; linarith
            · rw [leafVHi_81]; linarith
            · rw [InTri2D, leafEdges_81]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨82, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_82]; linarith
            · rw [leafVHi_82]; linarith
            · rw [InTri2D, leafEdges_82]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨114, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_114]; linarith
          · rw [leafVHi_114]; linarith
          · rw [InTri2D, leafEdges_114]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨151, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_151]; linarith
          · rw [leafVHi_151]; linarith
          · rw [InTri2D, leafEdges_151]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        refine ⟨154, by omega, ?_, ?_, ?_⟩
        · rw [leafVLo_154]; linarith
        · rw [leafVHi_154]; linarith
        · rw [InTri2D, leafEdges_154]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_02 {v p1 p2 : ℝ} (hva : ((3 : ℝ) / 16) ≤ v) (hvb : v ≤ ((7 : ℝ) / 32))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (16 : ℝ) * p1 + (32 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨3, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_3]; linarith
          · rw [leafVHi_3]; linarith
          · rw [InTri2D, leafEdges_3]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨5, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_5]; linarith
            · rw [leafVHi_5]; linarith
            · rw [InTri2D, leafEdges_5]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨6, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_6]; linarith
            · rw [leafVHi_6]; linarith
            · rw [InTri2D, leafEdges_6]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨7, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_7]; linarith
          · rw [leafVHi_7]; linarith
          · rw [InTri2D, leafEdges_7]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨8, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_8]; linarith
          · rw [leafVHi_8]; linarith
          · rw [InTri2D, leafEdges_8]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨9, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_9]; linarith
          · rw [leafVHi_9]; linarith
          · rw [InTri2D, leafEdges_9]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨12, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_12]; linarith
            · rw [leafVHi_12]; linarith
            · rw [InTri2D, leafEdges_12]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨13, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_13]; linarith
            · rw [leafVHi_13]; linarith
            · rw [InTri2D, leafEdges_13]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨14, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_14]; linarith
          · rw [leafVHi_14]; linarith
          · rw [InTri2D, leafEdges_14]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨78, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_78]; linarith
          · rw [leafVHi_78]; linarith
          · rw [InTri2D, leafEdges_78]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨16, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_16]; linarith
          · rw [leafVHi_16]; linarith
          · rw [InTri2D, leafEdges_16]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨17, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_17]; linarith
          · rw [leafVHi_17]; linarith
          · rw [InTri2D, leafEdges_17]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (12 : ℝ) * p1 + (28 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨79, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_79]; linarith
            · rw [leafVHi_79]; linarith
            · rw [InTri2D, leafEdges_79]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨80, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_80]; linarith
            · rw [leafVHi_80]; linarith
            · rw [InTri2D, leafEdges_80]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (1 : ℝ) * p1 + (3 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨81, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_81]; linarith
            · rw [leafVHi_81]; linarith
            · rw [InTri2D, leafEdges_81]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨82, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_82]; linarith
            · rw [leafVHi_82]; linarith
            · rw [InTri2D, leafEdges_82]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨114, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_114]; linarith
          · rw [leafVHi_114]; linarith
          · rw [InTri2D, leafEdges_114]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨151, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_151]; linarith
          · rw [leafVHi_151]; linarith
          · rw [InTri2D, leafEdges_151]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        refine ⟨154, by omega, ?_, ?_, ?_⟩
        · rw [leafVLo_154]; linarith
        · rw [leafVHi_154]; linarith
        · rw [InTri2D, leafEdges_154]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_03 {v p1 p2 : ℝ} (hva : ((7 : ℝ) / 32) ≤ v) (hvb : v ≤ ((1 : ℝ) / 4))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (16 : ℝ) * p1 + (32 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨4, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_4]; linarith
          · rw [leafVHi_4]; linarith
          · rw [InTri2D, leafEdges_4]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨5, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_5]; linarith
            · rw [leafVHi_5]; linarith
            · rw [InTri2D, leafEdges_5]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨6, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_6]; linarith
            · rw [leafVHi_6]; linarith
            · rw [InTri2D, leafEdges_6]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨7, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_7]; linarith
          · rw [leafVHi_7]; linarith
          · rw [InTri2D, leafEdges_7]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨8, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_8]; linarith
          · rw [leafVHi_8]; linarith
          · rw [InTri2D, leafEdges_8]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨9, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_9]; linarith
          · rw [leafVHi_9]; linarith
          · rw [InTri2D, leafEdges_9]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨12, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_12]; linarith
            · rw [leafVHi_12]; linarith
            · rw [InTri2D, leafEdges_12]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨13, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_13]; linarith
            · rw [leafVHi_13]; linarith
            · rw [InTri2D, leafEdges_13]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨14, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_14]; linarith
          · rw [leafVHi_14]; linarith
          · rw [InTri2D, leafEdges_14]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨78, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_78]; linarith
          · rw [leafVHi_78]; linarith
          · rw [InTri2D, leafEdges_78]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨16, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_16]; linarith
          · rw [leafVHi_16]; linarith
          · rw [InTri2D, leafEdges_16]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨17, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_17]; linarith
          · rw [leafVHi_17]; linarith
          · rw [InTri2D, leafEdges_17]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (12 : ℝ) * p1 + (28 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨79, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_79]; linarith
            · rw [leafVHi_79]; linarith
            · rw [InTri2D, leafEdges_79]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨80, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_80]; linarith
            · rw [leafVHi_80]; linarith
            · rw [InTri2D, leafEdges_80]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (1 : ℝ) * p1 + (3 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨81, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_81]; linarith
            · rw [leafVHi_81]; linarith
            · rw [InTri2D, leafEdges_81]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨82, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_82]; linarith
            · rw [leafVHi_82]; linarith
            · rw [InTri2D, leafEdges_82]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨114, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_114]; linarith
          · rw [leafVHi_114]; linarith
          · rw [InTri2D, leafEdges_114]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨151, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_151]; linarith
          · rw [leafVHi_151]; linarith
          · rw [InTri2D, leafEdges_151]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        refine ⟨154, by omega, ?_, ?_, ?_⟩
        · rw [leafVLo_154]; linarith
        · rw [leafVHi_154]; linarith
        · rw [InTri2D, leafEdges_154]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_04 {v p1 p2 : ℝ} (hva : ((1 : ℝ) / 4) ≤ v) (hvb : v ≤ ((9 : ℝ) / 32))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (1 : ℝ) * p1 + (-1 : ℝ) * p2 ≤ 0
        ·
          by_cases hs4_5 : (16 : ℝ) * p1 + (-32 : ℝ) * p2 + (1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨26, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_26]; linarith
              · rw [leafVHi_26]; linarith
              · rw [InTri2D, leafEdges_26]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨28, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_28]; linarith
              · rw [leafVHi_28]; linarith
              · rw [InTri2D, leafEdges_28]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (32 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              by_cases hs6_7 : (32 : ℝ) * p1 + (32 : ℝ) * p2 + (-1 : ℝ) ≤ 0
              ·
                refine ⟨23, by omega, ?_, ?_, ?_⟩
                · rw [leafVLo_23]; linarith
                · rw [leafVHi_23]; linarith
                · rw [InTri2D, leafEdges_23]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
              ·
                refine ⟨24, by omega, ?_, ?_, ?_⟩
                · rw [leafVLo_24]; linarith
                · rw [leafVHi_24]; linarith
                · rw [InTri2D, leafEdges_24]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨25, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_25]; linarith
              · rw [leafVHi_25]; linarith
              · rw [InTri2D, leafEdges_25]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨18, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_18]; linarith
            · rw [leafVHi_18]; linarith
            · rw [InTri2D, leafEdges_18]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p1 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨19, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_19]; linarith
              · rw [leafVHi_19]; linarith
              · rw [InTri2D, leafEdges_19]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨21, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_21]; linarith
              · rw [leafVHi_21]; linarith
              · rw [InTri2D, leafEdges_21]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨40, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_40]; linarith
          · rw [leafVHi_40]; linarith
          · rw [InTri2D, leafEdges_40]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨42, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_42]; linarith
            · rw [leafVHi_42]; linarith
            · rw [InTri2D, leafEdges_42]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨44, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_44]; linarith
            · rw [leafVHi_44]; linarith
            · rw [InTri2D, leafEdges_44]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨47, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_47]; linarith
            · rw [leafVHi_47]; linarith
            · rw [InTri2D, leafEdges_47]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨50, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_50]; linarith
            · rw [leafVHi_50]; linarith
            · rw [InTri2D, leafEdges_50]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (40 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨55, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_55]; linarith
              · rw [leafVHi_55]; linarith
              · rw [InTri2D, leafEdges_55]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              by_cases hs6_7 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-3 : ℝ) ≤ 0
              ·
                refine ⟨56, by omega, ?_, ?_, ?_⟩
                · rw [leafVLo_56]; linarith
                · rw [leafVHi_56]; linarith
                · rw [InTri2D, leafEdges_56]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
              ·
                refine ⟨57, by omega, ?_, ?_, ?_⟩
                · rw [leafVLo_57]; linarith
                · rw [leafVHi_57]; linarith
                · rw [InTri2D, leafEdges_57]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨58, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_58]; linarith
              · rw [leafVHi_58]; linarith
              · rw [InTri2D, leafEdges_58]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨59, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_59]; linarith
              · rw [leafVHi_59]; linarith
              · rw [InTri2D, leafEdges_59]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨64, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_64]; linarith
            · rw [leafVHi_64]; linarith
            · rw [InTri2D, leafEdges_64]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨65, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_65]; linarith
            · rw [leafVHi_65]; linarith
            · rw [InTri2D, leafEdges_65]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨68, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_68]; linarith
            · rw [leafVHi_68]; linarith
            · rw [InTri2D, leafEdges_68]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨71, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_71]; linarith
            · rw [leafVHi_71]; linarith
            · rw [InTri2D, leafEdges_71]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨100, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_100]; linarith
            · rw [leafVHi_100]; linarith
            · rw [InTri2D, leafEdges_100]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨101, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_101]; linarith
            · rw [leafVHi_101]; linarith
            · rw [InTri2D, leafEdges_101]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              by_cases hs6_7 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
              ·
                refine ⟨107, by omega, ?_, ?_, ?_⟩
                · rw [leafVLo_107]; linarith
                · rw [leafVHi_107]; linarith
                · rw [InTri2D, leafEdges_107]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
              ·
                refine ⟨103, by omega, ?_, ?_, ?_⟩
                · rw [leafVLo_103]; linarith
                · rw [leafVHi_103]; linarith
                · rw [InTri2D, leafEdges_103]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨105, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_105]; linarith
              · rw [leafVHi_105]; linarith
              · rw [InTri2D, leafEdges_105]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨112, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_112]; linarith
            · rw [leafVHi_112]; linarith
            · rw [InTri2D, leafEdges_112]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨83, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_83]; linarith
              · rw [leafVHi_83]; linarith
              · rw [InTri2D, leafEdges_83]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨84, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_84]; linarith
              · rw [leafVHi_84]; linarith
              · rw [InTri2D, leafEdges_84]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨85, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_85]; linarith
              · rw [leafVHi_85]; linarith
              · rw [InTri2D, leafEdges_85]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨86, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_86]; linarith
              · rw [leafVHi_86]; linarith
              · rw [InTri2D, leafEdges_86]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨92, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_92]; linarith
              · rw [leafVHi_92]; linarith
              · rw [InTri2D, leafEdges_92]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨93, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_93]; linarith
              · rw [leafVHi_93]; linarith
              · rw [InTri2D, leafEdges_93]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨91, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_91]; linarith
            · rw [leafVHi_91]; linarith
            · rw [InTri2D, leafEdges_91]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨117, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_117]; linarith
            · rw [leafVHi_117]; linarith
            · rw [InTri2D, leafEdges_117]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨120, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_120]; linarith
            · rw [leafVHi_120]; linarith
            · rw [InTri2D, leafEdges_120]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨125, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_125]; linarith
            · rw [leafVHi_125]; linarith
            · rw [InTri2D, leafEdges_125]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨126, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_126]; linarith
            · rw [leafVHi_126]; linarith
            · rw [InTri2D, leafEdges_126]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨115, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_115]; linarith
            · rw [leafVHi_115]; linarith
            · rw [InTri2D, leafEdges_115]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨149, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_149]; linarith
            · rw [leafVHi_149]; linarith
            · rw [InTri2D, leafEdges_149]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨152, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_152]; linarith
            · rw [leafVHi_152]; linarith
            · rw [InTri2D, leafEdges_152]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨155, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_155]; linarith
            · rw [leafVHi_155]; linarith
            · rw [InTri2D, leafEdges_155]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_05 {v p1 p2 : ℝ} (hva : ((9 : ℝ) / 32) ≤ v) (hvb : v ≤ ((5 : ℝ) / 16))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (1 : ℝ) * p1 + (-1 : ℝ) * p2 ≤ 0
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨27, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_27]; linarith
            · rw [leafVHi_27]; linarith
            · rw [InTri2D, leafEdges_27]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨29, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_29]; linarith
            · rw [leafVHi_29]; linarith
            · rw [InTri2D, leafEdges_29]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨20, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_20]; linarith
            · rw [leafVHi_20]; linarith
            · rw [InTri2D, leafEdges_20]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨22, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_22]; linarith
            · rw [leafVHi_22]; linarith
            · rw [InTri2D, leafEdges_22]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨41, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_41]; linarith
            · rw [leafVHi_41]; linarith
            · rw [InTri2D, leafEdges_41]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨43, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_43]; linarith
              · rw [leafVHi_43]; linarith
              · rw [InTri2D, leafEdges_43]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨45, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_45]; linarith
              · rw [leafVHi_45]; linarith
              · rw [InTri2D, leafEdges_45]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨48, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_48]; linarith
            · rw [leafVHi_48]; linarith
            · rw [InTri2D, leafEdges_48]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨50, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_50]; linarith
            · rw [leafVHi_50]; linarith
            · rw [InTri2D, leafEdges_50]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (40 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨55, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_55]; linarith
            · rw [leafVHi_55]; linarith
            · rw [InTri2D, leafEdges_55]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨56, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_56]; linarith
              · rw [leafVHi_56]; linarith
              · rw [InTri2D, leafEdges_56]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨57, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_57]; linarith
              · rw [leafVHi_57]; linarith
              · rw [InTri2D, leafEdges_57]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨58, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_58]; linarith
            · rw [leafVHi_58]; linarith
            · rw [InTri2D, leafEdges_58]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨59, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_59]; linarith
            · rw [leafVHi_59]; linarith
            · rw [InTri2D, leafEdges_59]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨64, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_64]; linarith
              · rw [leafVHi_64]; linarith
              · rw [InTri2D, leafEdges_64]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨65, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_65]; linarith
              · rw [leafVHi_65]; linarith
              · rw [InTri2D, leafEdges_65]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨68, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_68]; linarith
            · rw [leafVHi_68]; linarith
            · rw [InTri2D, leafEdges_68]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨100, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_100]; linarith
              · rw [leafVHi_100]; linarith
              · rw [InTri2D, leafEdges_100]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨101, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_101]; linarith
              · rw [leafVHi_101]; linarith
              · rw [InTri2D, leafEdges_101]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨83, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_83]; linarith
            · rw [leafVHi_83]; linarith
            · rw [InTri2D, leafEdges_83]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
            ·
              refine ⟨108, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_108]; linarith
              · rw [leafVHi_108]; linarith
              · rw [InTri2D, leafEdges_108]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨104, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_104]; linarith
              · rw [leafVHi_104]; linarith
              · rw [InTri2D, leafEdges_104]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨105, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_105]; linarith
            · rw [leafVHi_105]; linarith
            · rw [InTri2D, leafEdges_105]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨71, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_71]; linarith
            · rw [leafVHi_71]; linarith
            · rw [InTri2D, leafEdges_71]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨112, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_112]; linarith
            · rw [leafVHi_112]; linarith
            · rw [InTri2D, leafEdges_112]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨84, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_84]; linarith
              · rw [leafVHi_84]; linarith
              · rw [InTri2D, leafEdges_84]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨85, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_85]; linarith
              · rw [leafVHi_85]; linarith
              · rw [InTri2D, leafEdges_85]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨86, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_86]; linarith
            · rw [leafVHi_86]; linarith
            · rw [InTri2D, leafEdges_86]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨92, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_92]; linarith
              · rw [leafVHi_92]; linarith
              · rw [InTri2D, leafEdges_92]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨93, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_93]; linarith
              · rw [leafVHi_93]; linarith
              · rw [InTri2D, leafEdges_93]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨91, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_91]; linarith
            · rw [leafVHi_91]; linarith
            · rw [InTri2D, leafEdges_91]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨117, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_117]; linarith
            · rw [leafVHi_117]; linarith
            · rw [InTri2D, leafEdges_117]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨120, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_120]; linarith
            · rw [leafVHi_120]; linarith
            · rw [InTri2D, leafEdges_120]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨125, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_125]; linarith
            · rw [leafVHi_125]; linarith
            · rw [InTri2D, leafEdges_125]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨126, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_126]; linarith
            · rw [leafVHi_126]; linarith
            · rw [InTri2D, leafEdges_126]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨115, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_115]; linarith
            · rw [leafVHi_115]; linarith
            · rw [InTri2D, leafEdges_115]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨149, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_149]; linarith
            · rw [leafVHi_149]; linarith
            · rw [InTri2D, leafEdges_149]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨152, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_152]; linarith
            · rw [leafVHi_152]; linarith
            · rw [InTri2D, leafEdges_152]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨155, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_155]; linarith
            · rw [leafVHi_155]; linarith
            · rw [InTri2D, leafEdges_155]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_06 {v p1 p2 : ℝ} (hva : ((5 : ℝ) / 16) ≤ v) (hvb : v ≤ ((11 : ℝ) / 32))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨30, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_30]; linarith
            · rw [leafVHi_30]; linarith
            · rw [InTri2D, leafEdges_30]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨31, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_31]; linarith
              · rw [leafVHi_31]; linarith
              · rw [InTri2D, leafEdges_31]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨32, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_32]; linarith
              · rw [leafVHi_32]; linarith
              · rw [InTri2D, leafEdges_32]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨46, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_46]; linarith
            · rw [leafVHi_46]; linarith
            · rw [InTri2D, leafEdges_46]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨49, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_49]; linarith
              · rw [leafVHi_49]; linarith
              · rw [InTri2D, leafEdges_49]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨51, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_51]; linarith
              · rw [leafVHi_51]; linarith
              · rw [InTri2D, leafEdges_51]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (40 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨55, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_55]; linarith
            · rw [leafVHi_55]; linarith
            · rw [InTri2D, leafEdges_55]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨56, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_56]; linarith
              · rw [leafVHi_56]; linarith
              · rw [InTri2D, leafEdges_56]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨57, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_57]; linarith
              · rw [leafVHi_57]; linarith
              · rw [InTri2D, leafEdges_57]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨58, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_58]; linarith
            · rw [leafVHi_58]; linarith
            · rw [InTri2D, leafEdges_58]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨59, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_59]; linarith
            · rw [leafVHi_59]; linarith
            · rw [InTri2D, leafEdges_59]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨64, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_64]; linarith
            · rw [leafVHi_64]; linarith
            · rw [InTri2D, leafEdges_64]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨65, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_65]; linarith
            · rw [leafVHi_65]; linarith
            · rw [InTri2D, leafEdges_65]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨68, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_68]; linarith
          · rw [leafVHi_68]; linarith
          · rw [InTri2D, leafEdges_68]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨100, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_100]; linarith
            · rw [leafVHi_100]; linarith
            · rw [InTri2D, leafEdges_100]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨102, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_102]; linarith
            · rw [leafVHi_102]; linarith
            · rw [InTri2D, leafEdges_102]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨83, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_83]; linarith
          · rw [leafVHi_83]; linarith
          · rw [InTri2D, leafEdges_83]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨109, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_109]; linarith
            · rw [leafVHi_109]; linarith
            · rw [InTri2D, leafEdges_109]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨106, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_106]; linarith
            · rw [leafVHi_106]; linarith
            · rw [InTri2D, leafEdges_106]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨71, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_71]; linarith
            · rw [leafVHi_71]; linarith
            · rw [InTri2D, leafEdges_71]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨112, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_112]; linarith
            · rw [leafVHi_112]; linarith
            · rw [InTri2D, leafEdges_112]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨84, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_84]; linarith
            · rw [leafVHi_84]; linarith
            · rw [InTri2D, leafEdges_84]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨87, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_87]; linarith
            · rw [leafVHi_87]; linarith
            · rw [InTri2D, leafEdges_87]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨92, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_92]; linarith
              · rw [leafVHi_92]; linarith
              · rw [InTri2D, leafEdges_92]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨94, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_94]; linarith
              · rw [leafVHi_94]; linarith
              · rw [InTri2D, leafEdges_94]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨91, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_91]; linarith
            · rw [leafVHi_91]; linarith
            · rw [InTri2D, leafEdges_91]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨118, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_118]; linarith
              · rw [leafVHi_118]; linarith
              · rw [InTri2D, leafEdges_118]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨121, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_121]; linarith
              · rw [leafVHi_121]; linarith
              · rw [InTri2D, leafEdges_121]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨123, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_123]; linarith
            · rw [leafVHi_123]; linarith
            · rw [InTri2D, leafEdges_123]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨115, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_115]; linarith
              · rw [leafVHi_115]; linarith
              · rw [InTri2D, leafEdges_115]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨149, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_149]; linarith
              · rw [leafVHi_149]; linarith
              · rw [InTri2D, leafEdges_149]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨152, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_152]; linarith
              · rw [leafVHi_152]; linarith
              · rw [InTri2D, leafEdges_152]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨155, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_155]; linarith
              · rw [leafVHi_155]; linarith
              · rw [InTri2D, leafEdges_155]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨125, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_125]; linarith
            · rw [leafVHi_125]; linarith
            · rw [InTri2D, leafEdges_125]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-15 : ℝ) ≤ 0
            ·
              refine ⟨127, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_127]; linarith
              · rw [leafVHi_127]; linarith
              · rw [InTri2D, leafEdges_127]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨129, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_129]; linarith
              · rw [leafVHi_129]; linarith
              · rw [InTri2D, leafEdges_129]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨132, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_132]; linarith
            · rw [leafVHi_132]; linarith
            · rw [InTri2D, leafEdges_132]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨137, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_137]; linarith
            · rw [leafVHi_137]; linarith
            · rw [InTri2D, leafEdges_137]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_07 {v p1 p2 : ℝ} (hva : ((11 : ℝ) / 32) ≤ v) (hvb : v ≤ ((45 : ℝ) / 128))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (16 : ℝ) * p1 + (32 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨30, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_30]; linarith
            · rw [leafVHi_30]; linarith
            · rw [InTri2D, leafEdges_30]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨31, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_31]; linarith
              · rw [leafVHi_31]; linarith
              · rw [InTri2D, leafEdges_31]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨33, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_33]; linarith
              · rw [leafVHi_33]; linarith
              · rw [InTri2D, leafEdges_33]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (32 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨35, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_35]; linarith
            · rw [leafVHi_35]; linarith
            · rw [InTri2D, leafEdges_35]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨37, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_37]; linarith
            · rw [leafVHi_37]; linarith
            · rw [InTri2D, leafEdges_37]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨46, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_46]; linarith
          · rw [leafVHi_46]; linarith
          · rw [InTri2D, leafEdges_46]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨49, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_49]; linarith
            · rw [leafVHi_49]; linarith
            · rw [InTri2D, leafEdges_49]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨51, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_51]; linarith
            · rw [leafVHi_51]; linarith
            · rw [InTri2D, leafEdges_51]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (40 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨55, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_55]; linarith
            · rw [leafVHi_55]; linarith
            · rw [InTri2D, leafEdges_55]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨56, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_56]; linarith
              · rw [leafVHi_56]; linarith
              · rw [InTri2D, leafEdges_56]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨57, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_57]; linarith
              · rw [leafVHi_57]; linarith
              · rw [InTri2D, leafEdges_57]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨58, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_58]; linarith
            · rw [leafVHi_58]; linarith
            · rw [InTri2D, leafEdges_58]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨59, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_59]; linarith
            · rw [leafVHi_59]; linarith
            · rw [InTri2D, leafEdges_59]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨64, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_64]; linarith
              · rw [leafVHi_64]; linarith
              · rw [InTri2D, leafEdges_64]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨65, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_65]; linarith
              · rw [leafVHi_65]; linarith
              · rw [InTri2D, leafEdges_65]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨68, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_68]; linarith
            · rw [leafVHi_68]; linarith
            · rw [InTri2D, leafEdges_68]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨100, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_100]; linarith
              · rw [leafVHi_100]; linarith
              · rw [InTri2D, leafEdges_100]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨102, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_102]; linarith
              · rw [leafVHi_102]; linarith
              · rw [InTri2D, leafEdges_102]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨83, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_83]; linarith
            · rw [leafVHi_83]; linarith
            · rw [InTri2D, leafEdges_83]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨109, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_109]; linarith
            · rw [leafVHi_109]; linarith
            · rw [InTri2D, leafEdges_109]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨106, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_106]; linarith
            · rw [leafVHi_106]; linarith
            · rw [InTri2D, leafEdges_106]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨71, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_71]; linarith
            · rw [leafVHi_71]; linarith
            · rw [InTri2D, leafEdges_71]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨112, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_112]; linarith
            · rw [leafVHi_112]; linarith
            · rw [InTri2D, leafEdges_112]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨84, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_84]; linarith
            · rw [leafVHi_84]; linarith
            · rw [InTri2D, leafEdges_84]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨87, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_87]; linarith
            · rw [leafVHi_87]; linarith
            · rw [InTri2D, leafEdges_87]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨92, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_92]; linarith
              · rw [leafVHi_92]; linarith
              · rw [InTri2D, leafEdges_92]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨94, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_94]; linarith
              · rw [leafVHi_94]; linarith
              · rw [InTri2D, leafEdges_94]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨91, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_91]; linarith
            · rw [leafVHi_91]; linarith
            · rw [InTri2D, leafEdges_91]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨119, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_119]; linarith
              · rw [leafVHi_119]; linarith
              · rw [InTri2D, leafEdges_119]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨122, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_122]; linarith
              · rw [leafVHi_122]; linarith
              · rw [InTri2D, leafEdges_122]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨124, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_124]; linarith
            · rw [leafVHi_124]; linarith
            · rw [InTri2D, leafEdges_124]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨115, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_115]; linarith
              · rw [leafVHi_115]; linarith
              · rw [InTri2D, leafEdges_115]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨149, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_149]; linarith
              · rw [leafVHi_149]; linarith
              · rw [InTri2D, leafEdges_149]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨152, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_152]; linarith
              · rw [leafVHi_152]; linarith
              · rw [InTri2D, leafEdges_152]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨155, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_155]; linarith
              · rw [leafVHi_155]; linarith
              · rw [InTri2D, leafEdges_155]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨125, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_125]; linarith
            · rw [leafVHi_125]; linarith
            · rw [InTri2D, leafEdges_125]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-15 : ℝ) ≤ 0
            ·
              refine ⟨128, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_128]; linarith
              · rw [leafVHi_128]; linarith
              · rw [InTri2D, leafEdges_128]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨130, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_130]; linarith
              · rw [leafVHi_130]; linarith
              · rw [InTri2D, leafEdges_130]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (16 : ℝ) * p1 + (-13 : ℝ) ≤ 0
            ·
              refine ⟨133, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_133]; linarith
              · rw [leafVHi_133]; linarith
              · rw [InTri2D, leafEdges_133]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨135, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_135]; linarith
              · rw [leafVHi_135]; linarith
              · rw [InTri2D, leafEdges_135]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨138, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_138]; linarith
            · rw [leafVHi_138]; linarith
            · rw [InTri2D, leafEdges_138]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_08 {v p1 p2 : ℝ} (hva : ((45 : ℝ) / 128) ≤ v) (hvb : v ≤ ((23 : ℝ) / 64))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (16 : ℝ) * p1 + (32 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨30, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_30]; linarith
            · rw [leafVHi_30]; linarith
            · rw [InTri2D, leafEdges_30]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨31, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_31]; linarith
              · rw [leafVHi_31]; linarith
              · rw [InTri2D, leafEdges_31]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨33, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_33]; linarith
              · rw [leafVHi_33]; linarith
              · rw [InTri2D, leafEdges_33]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (32 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨35, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_35]; linarith
            · rw [leafVHi_35]; linarith
            · rw [InTri2D, leafEdges_35]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨38, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_38]; linarith
            · rw [leafVHi_38]; linarith
            · rw [InTri2D, leafEdges_38]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨46, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_46]; linarith
          · rw [leafVHi_46]; linarith
          · rw [InTri2D, leafEdges_46]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨49, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_49]; linarith
            · rw [leafVHi_49]; linarith
            · rw [InTri2D, leafEdges_49]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨51, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_51]; linarith
            · rw [leafVHi_51]; linarith
            · rw [InTri2D, leafEdges_51]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (40 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨55, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_55]; linarith
            · rw [leafVHi_55]; linarith
            · rw [InTri2D, leafEdges_55]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨56, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_56]; linarith
              · rw [leafVHi_56]; linarith
              · rw [InTri2D, leafEdges_56]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨57, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_57]; linarith
              · rw [leafVHi_57]; linarith
              · rw [InTri2D, leafEdges_57]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨58, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_58]; linarith
            · rw [leafVHi_58]; linarith
            · rw [InTri2D, leafEdges_58]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨59, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_59]; linarith
            · rw [leafVHi_59]; linarith
            · rw [InTri2D, leafEdges_59]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨64, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_64]; linarith
              · rw [leafVHi_64]; linarith
              · rw [InTri2D, leafEdges_64]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨65, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_65]; linarith
              · rw [leafVHi_65]; linarith
              · rw [InTri2D, leafEdges_65]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨68, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_68]; linarith
            · rw [leafVHi_68]; linarith
            · rw [InTri2D, leafEdges_68]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨100, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_100]; linarith
              · rw [leafVHi_100]; linarith
              · rw [InTri2D, leafEdges_100]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨102, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_102]; linarith
              · rw [leafVHi_102]; linarith
              · rw [InTri2D, leafEdges_102]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨83, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_83]; linarith
            · rw [leafVHi_83]; linarith
            · rw [InTri2D, leafEdges_83]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨109, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_109]; linarith
            · rw [leafVHi_109]; linarith
            · rw [InTri2D, leafEdges_109]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨106, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_106]; linarith
            · rw [leafVHi_106]; linarith
            · rw [InTri2D, leafEdges_106]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨71, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_71]; linarith
            · rw [leafVHi_71]; linarith
            · rw [InTri2D, leafEdges_71]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨112, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_112]; linarith
            · rw [leafVHi_112]; linarith
            · rw [InTri2D, leafEdges_112]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨84, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_84]; linarith
            · rw [leafVHi_84]; linarith
            · rw [InTri2D, leafEdges_84]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨87, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_87]; linarith
            · rw [leafVHi_87]; linarith
            · rw [InTri2D, leafEdges_87]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨92, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_92]; linarith
              · rw [leafVHi_92]; linarith
              · rw [InTri2D, leafEdges_92]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨94, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_94]; linarith
              · rw [leafVHi_94]; linarith
              · rw [InTri2D, leafEdges_94]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨91, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_91]; linarith
            · rw [leafVHi_91]; linarith
            · rw [InTri2D, leafEdges_91]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨119, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_119]; linarith
              · rw [leafVHi_119]; linarith
              · rw [InTri2D, leafEdges_119]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨122, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_122]; linarith
              · rw [leafVHi_122]; linarith
              · rw [InTri2D, leafEdges_122]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨124, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_124]; linarith
            · rw [leafVHi_124]; linarith
            · rw [InTri2D, leafEdges_124]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨115, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_115]; linarith
              · rw [leafVHi_115]; linarith
              · rw [InTri2D, leafEdges_115]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨149, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_149]; linarith
              · rw [leafVHi_149]; linarith
              · rw [InTri2D, leafEdges_149]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨152, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_152]; linarith
              · rw [leafVHi_152]; linarith
              · rw [InTri2D, leafEdges_152]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨155, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_155]; linarith
              · rw [leafVHi_155]; linarith
              · rw [InTri2D, leafEdges_155]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨125, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_125]; linarith
            · rw [leafVHi_125]; linarith
            · rw [InTri2D, leafEdges_125]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-15 : ℝ) ≤ 0
            ·
              refine ⟨128, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_128]; linarith
              · rw [leafVHi_128]; linarith
              · rw [InTri2D, leafEdges_128]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨130, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_130]; linarith
              · rw [leafVHi_130]; linarith
              · rw [InTri2D, leafEdges_130]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (16 : ℝ) * p1 + (-13 : ℝ) ≤ 0
            ·
              refine ⟨133, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_133]; linarith
              · rw [leafVHi_133]; linarith
              · rw [InTri2D, leafEdges_133]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨135, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_135]; linarith
              · rw [leafVHi_135]; linarith
              · rw [InTri2D, leafEdges_135]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨138, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_138]; linarith
            · rw [leafVHi_138]; linarith
            · rw [InTri2D, leafEdges_138]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_09 {v p1 p2 : ℝ} (hva : ((23 : ℝ) / 64) ≤ v) (hvb : v ≤ ((3 : ℝ) / 8))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (16 : ℝ) * p1 + (32 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨30, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_30]; linarith
            · rw [leafVHi_30]; linarith
            · rw [InTri2D, leafEdges_30]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨31, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_31]; linarith
              · rw [leafVHi_31]; linarith
              · rw [InTri2D, leafEdges_31]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨34, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_34]; linarith
              · rw [leafVHi_34]; linarith
              · rw [InTri2D, leafEdges_34]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (32 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨36, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_36]; linarith
            · rw [leafVHi_36]; linarith
            · rw [InTri2D, leafEdges_36]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨39, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_39]; linarith
            · rw [leafVHi_39]; linarith
            · rw [InTri2D, leafEdges_39]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨46, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_46]; linarith
          · rw [leafVHi_46]; linarith
          · rw [InTri2D, leafEdges_46]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨49, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_49]; linarith
            · rw [leafVHi_49]; linarith
            · rw [InTri2D, leafEdges_49]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨51, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_51]; linarith
            · rw [leafVHi_51]; linarith
            · rw [InTri2D, leafEdges_51]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (40 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨55, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_55]; linarith
            · rw [leafVHi_55]; linarith
            · rw [InTri2D, leafEdges_55]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨56, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_56]; linarith
              · rw [leafVHi_56]; linarith
              · rw [InTri2D, leafEdges_56]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨57, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_57]; linarith
              · rw [leafVHi_57]; linarith
              · rw [InTri2D, leafEdges_57]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨58, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_58]; linarith
            · rw [leafVHi_58]; linarith
            · rw [InTri2D, leafEdges_58]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨59, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_59]; linarith
            · rw [leafVHi_59]; linarith
            · rw [InTri2D, leafEdges_59]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨64, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_64]; linarith
              · rw [leafVHi_64]; linarith
              · rw [InTri2D, leafEdges_64]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨65, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_65]; linarith
              · rw [leafVHi_65]; linarith
              · rw [InTri2D, leafEdges_65]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨68, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_68]; linarith
            · rw [leafVHi_68]; linarith
            · rw [InTri2D, leafEdges_68]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨100, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_100]; linarith
              · rw [leafVHi_100]; linarith
              · rw [InTri2D, leafEdges_100]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨102, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_102]; linarith
              · rw [leafVHi_102]; linarith
              · rw [InTri2D, leafEdges_102]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨83, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_83]; linarith
            · rw [leafVHi_83]; linarith
            · rw [InTri2D, leafEdges_83]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨109, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_109]; linarith
            · rw [leafVHi_109]; linarith
            · rw [InTri2D, leafEdges_109]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨106, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_106]; linarith
            · rw [leafVHi_106]; linarith
            · rw [InTri2D, leafEdges_106]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨71, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_71]; linarith
            · rw [leafVHi_71]; linarith
            · rw [InTri2D, leafEdges_71]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨112, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_112]; linarith
            · rw [leafVHi_112]; linarith
            · rw [InTri2D, leafEdges_112]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨84, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_84]; linarith
            · rw [leafVHi_84]; linarith
            · rw [InTri2D, leafEdges_84]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨87, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_87]; linarith
            · rw [leafVHi_87]; linarith
            · rw [InTri2D, leafEdges_87]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨92, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_92]; linarith
              · rw [leafVHi_92]; linarith
              · rw [InTri2D, leafEdges_92]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨94, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_94]; linarith
              · rw [leafVHi_94]; linarith
              · rw [InTri2D, leafEdges_94]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨91, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_91]; linarith
            · rw [leafVHi_91]; linarith
            · rw [InTri2D, leafEdges_91]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨119, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_119]; linarith
              · rw [leafVHi_119]; linarith
              · rw [InTri2D, leafEdges_119]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨122, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_122]; linarith
              · rw [leafVHi_122]; linarith
              · rw [InTri2D, leafEdges_122]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨124, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_124]; linarith
            · rw [leafVHi_124]; linarith
            · rw [InTri2D, leafEdges_124]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨115, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_115]; linarith
              · rw [leafVHi_115]; linarith
              · rw [InTri2D, leafEdges_115]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨149, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_149]; linarith
              · rw [leafVHi_149]; linarith
              · rw [InTri2D, leafEdges_149]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨152, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_152]; linarith
              · rw [leafVHi_152]; linarith
              · rw [InTri2D, leafEdges_152]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨155, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_155]; linarith
              · rw [leafVHi_155]; linarith
              · rw [InTri2D, leafEdges_155]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨125, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_125]; linarith
            · rw [leafVHi_125]; linarith
            · rw [InTri2D, leafEdges_125]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-15 : ℝ) ≤ 0
            ·
              refine ⟨128, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_128]; linarith
              · rw [leafVHi_128]; linarith
              · rw [InTri2D, leafEdges_128]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨131, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_131]; linarith
              · rw [leafVHi_131]; linarith
              · rw [InTri2D, leafEdges_131]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (16 : ℝ) * p1 + (-13 : ℝ) ≤ 0
            ·
              refine ⟨134, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_134]; linarith
              · rw [leafVHi_134]; linarith
              · rw [InTri2D, leafEdges_134]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨136, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_136]; linarith
              · rw [leafVHi_136]; linarith
              · rw [InTri2D, leafEdges_136]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨139, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_139]; linarith
            · rw [leafVHi_139]; linarith
            · rw [InTri2D, leafEdges_139]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_10 {v p1 p2 : ℝ} (hva : ((3 : ℝ) / 8) ≤ v) (hvb : v ≤ ((7 : ℝ) / 16))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨52, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_52]; linarith
          · rw [leafVHi_52]; linarith
          · rw [InTri2D, leafEdges_52]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨54, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_54]; linarith
            · rw [leafVHi_54]; linarith
            · rw [InTri2D, leafEdges_54]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨63, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_63]; linarith
            · rw [leafVHi_63]; linarith
            · rw [InTri2D, leafEdges_63]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨60, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_60]; linarith
          · rw [leafVHi_60]; linarith
          · rw [InTri2D, leafEdges_60]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨61, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_61]; linarith
          · rw [leafVHi_61]; linarith
          · rw [InTri2D, leafEdges_61]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨66, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_66]; linarith
          · rw [leafVHi_66]; linarith
          · rw [InTri2D, leafEdges_66]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨69, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_69]; linarith
          · rw [leafVHi_69]; linarith
          · rw [InTri2D, leafEdges_69]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨72, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_72]; linarith
          · rw [leafVHi_72]; linarith
          · rw [InTri2D, leafEdges_72]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨74, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_74]; linarith
          · rw [leafVHi_74]; linarith
          · rw [InTri2D, leafEdges_74]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨110, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_110]; linarith
              · rw [leafVHi_110]; linarith
              · rw [InTri2D, leafEdges_110]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨88, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_88]; linarith
              · rw [leafVHi_88]; linarith
              · rw [InTri2D, leafEdges_88]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨113, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_113]; linarith
            · rw [leafVHi_113]; linarith
            · rw [InTri2D, leafEdges_113]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨90, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_90]; linarith
            · rw [leafVHi_90]; linarith
            · rw [InTri2D, leafEdges_90]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨99, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_99]; linarith
            · rw [leafVHi_99]; linarith
            · rw [InTri2D, leafEdges_99]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (-7 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨95, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_95]; linarith
            · rw [leafVHi_95]; linarith
            · rw [InTri2D, leafEdges_95]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨98, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_98]; linarith
            · rw [leafVHi_98]; linarith
            · rw [InTri2D, leafEdges_98]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (-16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨97, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_97]; linarith
            · rw [leafVHi_97]; linarith
            · rw [InTri2D, leafEdges_97]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨96, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_96]; linarith
            · rw [leafVHi_96]; linarith
            · rw [InTri2D, leafEdges_96]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (-7 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨140, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_140]; linarith
            · rw [leafVHi_140]; linarith
            · rw [InTri2D, leafEdges_140]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨141, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_141]; linarith
              · rw [leafVHi_141]; linarith
              · rw [InTri2D, leafEdges_141]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨148, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_148]; linarith
              · rw [leafVHi_148]; linarith
              · rw [InTri2D, leafEdges_148]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨142, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_142]; linarith
            · rw [leafVHi_142]; linarith
            · rw [InTri2D, leafEdges_142]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨143, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_143]; linarith
            · rw [leafVHi_143]; linarith
            · rw [InTri2D, leafEdges_143]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨116, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_116]; linarith
            · rw [leafVHi_116]; linarith
            · rw [InTri2D, leafEdges_116]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨150, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_150]; linarith
            · rw [leafVHi_150]; linarith
            · rw [InTri2D, leafEdges_150]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨153, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_153]; linarith
            · rw [leafVHi_153]; linarith
            · rw [InTri2D, leafEdges_153]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨156, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_156]; linarith
            · rw [leafVHi_156]; linarith
            · rw [InTri2D, leafEdges_156]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_11 {v p1 p2 : ℝ} (hva : ((7 : ℝ) / 16) ≤ v) (hvb : v ≤ ((15 : ℝ) / 32))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨53, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_53]; linarith
          · rw [leafVHi_53]; linarith
          · rw [InTri2D, leafEdges_53]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨54, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_54]; linarith
            · rw [leafVHi_54]; linarith
            · rw [InTri2D, leafEdges_54]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨63, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_63]; linarith
            · rw [leafVHi_63]; linarith
            · rw [InTri2D, leafEdges_63]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨60, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_60]; linarith
          · rw [leafVHi_60]; linarith
          · rw [InTri2D, leafEdges_60]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨62, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_62]; linarith
          · rw [leafVHi_62]; linarith
          · rw [InTri2D, leafEdges_62]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨67, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_67]; linarith
          · rw [leafVHi_67]; linarith
          · rw [InTri2D, leafEdges_67]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨70, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_70]; linarith
            · rw [leafVHi_70]; linarith
            · rw [InTri2D, leafEdges_70]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨73, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_73]; linarith
            · rw [leafVHi_73]; linarith
            · rw [InTri2D, leafEdges_73]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
        ·
          refine ⟨75, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_75]; linarith
          · rw [leafVHi_75]; linarith
          · rw [InTri2D, leafEdges_75]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨77, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_77]; linarith
          · rw [leafVHi_77]; linarith
          · rw [InTri2D, leafEdges_77]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨111, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_111]; linarith
            · rw [leafVHi_111]; linarith
            · rw [InTri2D, leafEdges_111]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨89, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_89]; linarith
            · rw [leafVHi_89]; linarith
            · rw [InTri2D, leafEdges_89]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨90, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_90]; linarith
            · rw [leafVHi_90]; linarith
            · rw [InTri2D, leafEdges_90]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨99, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_99]; linarith
              · rw [leafVHi_99]; linarith
              · rw [InTri2D, leafEdges_99]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨140, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_140]; linarith
              · rw [leafVHi_140]; linarith
              · rw [InTri2D, leafEdges_140]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨113, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_113]; linarith
            · rw [leafVHi_113]; linarith
            · rw [InTri2D, leafEdges_113]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨116, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_116]; linarith
            · rw [leafVHi_116]; linarith
            · rw [InTri2D, leafEdges_116]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨150, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_150]; linarith
              · rw [leafVHi_150]; linarith
              · rw [InTri2D, leafEdges_150]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨153, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_153]; linarith
              · rw [leafVHi_153]; linarith
              · rw [InTri2D, leafEdges_153]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨156, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_156]; linarith
            · rw [leafVHi_156]; linarith
            · rw [InTri2D, leafEdges_156]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (-7 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨95, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_95]; linarith
            · rw [leafVHi_95]; linarith
            · rw [InTri2D, leafEdges_95]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨98, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_98]; linarith
            · rw [leafVHi_98]; linarith
            · rw [InTri2D, leafEdges_98]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨144, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_144]; linarith
            · rw [leafVHi_144]; linarith
            · rw [InTri2D, leafEdges_144]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨148, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_148]; linarith
            · rw [leafVHi_148]; linarith
            · rw [InTri2D, leafEdges_148]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (16 : ℝ) * p1 + (48 : ℝ) * p2 + (-17 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (-16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨97, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_97]; linarith
              · rw [leafVHi_97]; linarith
              · rw [InTri2D, leafEdges_97]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨96, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_96]; linarith
              · rw [leafVHi_96]; linarith
              · rw [InTri2D, leafEdges_96]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨145, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_145]; linarith
            · rw [leafVHi_145]; linarith
            · rw [InTri2D, leafEdges_145]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨146, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_146]; linarith
            · rw [leafVHi_146]; linarith
            · rw [InTri2D, leafEdges_146]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨147, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_147]; linarith
            · rw [leafVHi_147]; linarith
            · rw [InTri2D, leafEdges_147]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_12 {v p1 p2 : ℝ} (hva : ((15 : ℝ) / 32) ≤ v) (hvb : v ≤ ((1 : ℝ) / 2))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨53, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_53]; linarith
          · rw [leafVHi_53]; linarith
          · rw [InTri2D, leafEdges_53]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨54, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_54]; linarith
            · rw [leafVHi_54]; linarith
            · rw [InTri2D, leafEdges_54]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨63, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_63]; linarith
            · rw [leafVHi_63]; linarith
            · rw [InTri2D, leafEdges_63]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨60, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_60]; linarith
          · rw [leafVHi_60]; linarith
          · rw [InTri2D, leafEdges_60]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨62, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_62]; linarith
          · rw [leafVHi_62]; linarith
          · rw [InTri2D, leafEdges_62]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨67, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_67]; linarith
          · rw [leafVHi_67]; linarith
          · rw [InTri2D, leafEdges_67]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨70, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_70]; linarith
            · rw [leafVHi_70]; linarith
            · rw [InTri2D, leafEdges_70]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨73, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_73]; linarith
            · rw [leafVHi_73]; linarith
            · rw [InTri2D, leafEdges_73]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
        ·
          refine ⟨76, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_76]; linarith
          · rw [leafVHi_76]; linarith
          · rw [InTri2D, leafEdges_76]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨77, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_77]; linarith
          · rw [leafVHi_77]; linarith
          · rw [InTri2D, leafEdges_77]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨111, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_111]; linarith
            · rw [leafVHi_111]; linarith
            · rw [InTri2D, leafEdges_111]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨89, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_89]; linarith
            · rw [leafVHi_89]; linarith
            · rw [InTri2D, leafEdges_89]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨90, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_90]; linarith
            · rw [leafVHi_90]; linarith
            · rw [InTri2D, leafEdges_90]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨99, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_99]; linarith
              · rw [leafVHi_99]; linarith
              · rw [InTri2D, leafEdges_99]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨140, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_140]; linarith
              · rw [leafVHi_140]; linarith
              · rw [InTri2D, leafEdges_140]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨113, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_113]; linarith
            · rw [leafVHi_113]; linarith
            · rw [InTri2D, leafEdges_113]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨116, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_116]; linarith
            · rw [leafVHi_116]; linarith
            · rw [InTri2D, leafEdges_116]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨150, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_150]; linarith
              · rw [leafVHi_150]; linarith
              · rw [InTri2D, leafEdges_150]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨153, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_153]; linarith
              · rw [leafVHi_153]; linarith
              · rw [InTri2D, leafEdges_153]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨156, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_156]; linarith
            · rw [leafVHi_156]; linarith
            · rw [InTri2D, leafEdges_156]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (-7 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨95, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_95]; linarith
            · rw [leafVHi_95]; linarith
            · rw [InTri2D, leafEdges_95]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨98, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_98]; linarith
            · rw [leafVHi_98]; linarith
            · rw [InTri2D, leafEdges_98]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨144, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_144]; linarith
            · rw [leafVHi_144]; linarith
            · rw [InTri2D, leafEdges_144]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨148, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_148]; linarith
            · rw [leafVHi_148]; linarith
            · rw [InTri2D, leafEdges_148]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (16 : ℝ) * p1 + (48 : ℝ) * p2 + (-17 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (-16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨97, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_97]; linarith
              · rw [leafVHi_97]; linarith
              · rw [InTri2D, leafEdges_97]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨96, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_96]; linarith
              · rw [leafVHi_96]; linarith
              · rw [InTri2D, leafEdges_96]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨145, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_145]; linarith
            · rw [leafVHi_145]; linarith
            · rw [InTri2D, leafEdges_145]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨146, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_146]; linarith
            · rw [leafVHi_146]; linarith
            · rw [InTri2D, leafEdges_146]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨147, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_147]; linarith
            · rw [leafVHi_147]; linarith
            · rw [InTri2D, leafEdges_147]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_13 {v p1 p2 : ℝ} (hva : ((1 : ℝ) / 2) ≤ v) (hvb : v ≤ ((33 : ℝ) / 64))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨157, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_157]; linarith
            · rw [leafVHi_157]; linarith
            · rw [InTri2D, leafEdges_157]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨165, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_165]; linarith
            · rw [leafVHi_165]; linarith
            · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨166, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_166]; linarith
            · rw [leafVHi_166]; linarith
            · rw [InTri2D, leafEdges_166]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨195, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_195]; linarith
            · rw [leafVHi_195]; linarith
            · rw [InTri2D, leafEdges_195]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨177, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_177]; linarith
            · rw [leafVHi_177]; linarith
            · rw [InTri2D, leafEdges_177]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨180, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_180]; linarith
            · rw [leafVHi_180]; linarith
            · rw [InTri2D, leafEdges_180]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨182, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_182]; linarith
              · rw [leafVHi_182]; linarith
              · rw [InTri2D, leafEdges_182]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨186, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_186]; linarith
              · rw [leafVHi_186]; linarith
              · rw [InTri2D, leafEdges_186]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨185, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_185]; linarith
            · rw [leafVHi_185]; linarith
            · rw [InTri2D, leafEdges_185]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨167, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_167]; linarith
            · rw [leafVHi_167]; linarith
            · rw [InTri2D, leafEdges_167]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨168, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_168]; linarith
            · rw [leafVHi_168]; linarith
            · rw [InTri2D, leafEdges_168]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨197, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_197]; linarith
            · rw [leafVHi_197]; linarith
            · rw [InTri2D, leafEdges_197]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨196, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_196]; linarith
            · rw [leafVHi_196]; linarith
            · rw [InTri2D, leafEdges_196]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨169, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_169]; linarith
              · rw [leafVHi_169]; linarith
              · rw [InTri2D, leafEdges_169]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨170, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_170]; linarith
              · rw [leafVHi_170]; linarith
              · rw [InTri2D, leafEdges_170]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨171, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_171]; linarith
            · rw [leafVHi_171]; linarith
            · rw [InTri2D, leafEdges_171]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨198, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_198]; linarith
          · rw [leafVHi_198]; linarith
          · rw [InTri2D, leafEdges_198]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨212, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_212]; linarith
            · rw [leafVHi_212]; linarith
            · rw [InTri2D, leafEdges_212]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨213, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_213]; linarith
            · rw [leafVHi_213]; linarith
            · rw [InTri2D, leafEdges_213]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨211, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_211]; linarith
            · rw [leafVHi_211]; linarith
            · rw [InTri2D, leafEdges_211]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨214, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_214]; linarith
            · rw [leafVHi_214]; linarith
            · rw [InTri2D, leafEdges_214]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨204, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_204]; linarith
            · rw [leafVHi_204]; linarith
            · rw [InTri2D, leafEdges_204]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨207, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_207]; linarith
            · rw [leafVHi_207]; linarith
            · rw [InTri2D, leafEdges_207]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨208, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_208]; linarith
              · rw [leafVHi_208]; linarith
              · rw [InTri2D, leafEdges_208]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨210, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_210]; linarith
              · rw [leafVHi_210]; linarith
              · rw [InTri2D, leafEdges_210]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨224, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_224]; linarith
            · rw [leafVHi_224]; linarith
            · rw [InTri2D, leafEdges_224]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨229, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_229]; linarith
            · rw [leafVHi_229]; linarith
            · rw [InTri2D, leafEdges_229]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨233, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_233]; linarith
            · rw [leafVHi_233]; linarith
            · rw [InTri2D, leafEdges_233]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨235, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_235]; linarith
            · rw [leafVHi_235]; linarith
            · rw [InTri2D, leafEdges_235]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨241, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_241]; linarith
            · rw [leafVHi_241]; linarith
            · rw [InTri2D, leafEdges_241]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
            ·
              refine ⟨244, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_244]; linarith
              · rw [leafVHi_244]; linarith
              · rw [InTri2D, leafEdges_244]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨247, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_247]; linarith
              · rw [leafVHi_247]; linarith
              · rw [InTri2D, leafEdges_247]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨254, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_254]; linarith
            · rw [leafVHi_254]; linarith
            · rw [InTri2D, leafEdges_254]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨257, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_257]; linarith
            · rw [leafVHi_257]; linarith
            · rw [InTri2D, leafEdges_257]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨261, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_261]; linarith
              · rw [leafVHi_261]; linarith
              · rw [InTri2D, leafEdges_261]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨263, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_263]; linarith
              · rw [leafVHi_263]; linarith
              · rw [InTri2D, leafEdges_263]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_14 {v p1 p2 : ℝ} (hva : ((33 : ℝ) / 64) ≤ v) (hvb : v ≤ ((17 : ℝ) / 32))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨157, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_157]; linarith
            · rw [leafVHi_157]; linarith
            · rw [InTri2D, leafEdges_157]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨165, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_165]; linarith
            · rw [leafVHi_165]; linarith
            · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨166, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_166]; linarith
            · rw [leafVHi_166]; linarith
            · rw [InTri2D, leafEdges_166]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨195, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_195]; linarith
            · rw [leafVHi_195]; linarith
            · rw [InTri2D, leafEdges_195]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨177, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_177]; linarith
            · rw [leafVHi_177]; linarith
            · rw [InTri2D, leafEdges_177]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨180, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_180]; linarith
            · rw [leafVHi_180]; linarith
            · rw [InTri2D, leafEdges_180]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨182, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_182]; linarith
              · rw [leafVHi_182]; linarith
              · rw [InTri2D, leafEdges_182]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨186, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_186]; linarith
              · rw [leafVHi_186]; linarith
              · rw [InTri2D, leafEdges_186]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨185, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_185]; linarith
            · rw [leafVHi_185]; linarith
            · rw [InTri2D, leafEdges_185]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨167, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_167]; linarith
            · rw [leafVHi_167]; linarith
            · rw [InTri2D, leafEdges_167]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨168, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_168]; linarith
            · rw [leafVHi_168]; linarith
            · rw [InTri2D, leafEdges_168]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨197, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_197]; linarith
            · rw [leafVHi_197]; linarith
            · rw [InTri2D, leafEdges_197]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨196, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_196]; linarith
            · rw [leafVHi_196]; linarith
            · rw [InTri2D, leafEdges_196]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨169, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_169]; linarith
              · rw [leafVHi_169]; linarith
              · rw [InTri2D, leafEdges_169]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨170, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_170]; linarith
              · rw [leafVHi_170]; linarith
              · rw [InTri2D, leafEdges_170]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨172, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_172]; linarith
            · rw [leafVHi_172]; linarith
            · rw [InTri2D, leafEdges_172]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨198, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_198]; linarith
          · rw [leafVHi_198]; linarith
          · rw [InTri2D, leafEdges_198]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨212, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_212]; linarith
            · rw [leafVHi_212]; linarith
            · rw [InTri2D, leafEdges_212]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨213, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_213]; linarith
            · rw [leafVHi_213]; linarith
            · rw [InTri2D, leafEdges_213]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨211, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_211]; linarith
            · rw [leafVHi_211]; linarith
            · rw [InTri2D, leafEdges_211]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨214, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_214]; linarith
            · rw [leafVHi_214]; linarith
            · rw [InTri2D, leafEdges_214]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨204, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_204]; linarith
            · rw [leafVHi_204]; linarith
            · rw [InTri2D, leafEdges_204]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨207, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_207]; linarith
            · rw [leafVHi_207]; linarith
            · rw [InTri2D, leafEdges_207]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨208, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_208]; linarith
              · rw [leafVHi_208]; linarith
              · rw [InTri2D, leafEdges_208]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨210, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_210]; linarith
              · rw [leafVHi_210]; linarith
              · rw [InTri2D, leafEdges_210]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨224, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_224]; linarith
            · rw [leafVHi_224]; linarith
            · rw [InTri2D, leafEdges_224]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨229, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_229]; linarith
            · rw [leafVHi_229]; linarith
            · rw [InTri2D, leafEdges_229]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨233, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_233]; linarith
            · rw [leafVHi_233]; linarith
            · rw [InTri2D, leafEdges_233]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨235, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_235]; linarith
            · rw [leafVHi_235]; linarith
            · rw [InTri2D, leafEdges_235]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨241, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_241]; linarith
            · rw [leafVHi_241]; linarith
            · rw [InTri2D, leafEdges_241]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
            ·
              refine ⟨244, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_244]; linarith
              · rw [leafVHi_244]; linarith
              · rw [InTri2D, leafEdges_244]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨247, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_247]; linarith
              · rw [leafVHi_247]; linarith
              · rw [InTri2D, leafEdges_247]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨254, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_254]; linarith
            · rw [leafVHi_254]; linarith
            · rw [InTri2D, leafEdges_254]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨257, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_257]; linarith
            · rw [leafVHi_257]; linarith
            · rw [InTri2D, leafEdges_257]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨261, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_261]; linarith
              · rw [leafVHi_261]; linarith
              · rw [InTri2D, leafEdges_261]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨263, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_263]; linarith
              · rw [leafVHi_263]; linarith
              · rw [InTri2D, leafEdges_263]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_15 {v p1 p2 : ℝ} (hva : ((17 : ℝ) / 32) ≤ v) (hvb : v ≤ ((35 : ℝ) / 64))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨157, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_157]; linarith
            · rw [leafVHi_157]; linarith
            · rw [InTri2D, leafEdges_157]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨165, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_165]; linarith
            · rw [leafVHi_165]; linarith
            · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨166, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_166]; linarith
            · rw [leafVHi_166]; linarith
            · rw [InTri2D, leafEdges_166]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨195, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_195]; linarith
            · rw [leafVHi_195]; linarith
            · rw [InTri2D, leafEdges_195]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨178, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_178]; linarith
            · rw [leafVHi_178]; linarith
            · rw [InTri2D, leafEdges_178]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨180, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_180]; linarith
            · rw [leafVHi_180]; linarith
            · rw [InTri2D, leafEdges_180]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨182, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_182]; linarith
              · rw [leafVHi_182]; linarith
              · rw [InTri2D, leafEdges_182]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨186, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_186]; linarith
              · rw [leafVHi_186]; linarith
              · rw [InTri2D, leafEdges_186]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨185, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_185]; linarith
            · rw [leafVHi_185]; linarith
            · rw [InTri2D, leafEdges_185]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨167, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_167]; linarith
            · rw [leafVHi_167]; linarith
            · rw [InTri2D, leafEdges_167]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨168, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_168]; linarith
            · rw [leafVHi_168]; linarith
            · rw [InTri2D, leafEdges_168]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨197, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_197]; linarith
            · rw [leafVHi_197]; linarith
            · rw [InTri2D, leafEdges_197]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨196, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_196]; linarith
            · rw [leafVHi_196]; linarith
            · rw [InTri2D, leafEdges_196]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨169, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_169]; linarith
              · rw [leafVHi_169]; linarith
              · rw [InTri2D, leafEdges_169]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨170, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_170]; linarith
              · rw [leafVHi_170]; linarith
              · rw [InTri2D, leafEdges_170]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨173, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_173]; linarith
            · rw [leafVHi_173]; linarith
            · rw [InTri2D, leafEdges_173]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨199, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_199]; linarith
          · rw [leafVHi_199]; linarith
          · rw [InTri2D, leafEdges_199]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨205, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_205]; linarith
            · rw [leafVHi_205]; linarith
            · rw [InTri2D, leafEdges_205]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
            ·
              by_cases hs6_7 : (16 : ℝ) * p1 + (32 : ℝ) * p2 + (-17 : ℝ) ≤ 0
              ·
                refine ⟨230, by omega, ?_, ?_, ?_⟩
                · rw [leafVLo_230]; linarith
                · rw [leafVHi_230]; linarith
                · rw [InTri2D, leafEdges_230]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
              ·
                refine ⟨231, by omega, ?_, ?_, ?_⟩
                · rw [leafVLo_231]; linarith
                · rw [leafVHi_231]; linarith
                · rw [InTri2D, leafEdges_231]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨234, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_234]; linarith
              · rw [leafVHi_234]; linarith
              · rw [InTri2D, leafEdges_234]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨235, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_235]; linarith
          · rw [leafVHi_235]; linarith
          · rw [InTri2D, leafEdges_235]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨207, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_207]; linarith
              · rw [leafVHi_207]; linarith
              · rw [InTri2D, leafEdges_207]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨241, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_241]; linarith
              · rw [leafVHi_241]; linarith
              · rw [InTri2D, leafEdges_241]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨208, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_208]; linarith
            · rw [leafVHi_208]; linarith
            · rw [InTri2D, leafEdges_208]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨244, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_244]; linarith
            · rw [leafVHi_244]; linarith
            · rw [InTri2D, leafEdges_244]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨247, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_247]; linarith
            · rw [leafVHi_247]; linarith
            · rw [InTri2D, leafEdges_247]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨210, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_210]; linarith
              · rw [leafVHi_210]; linarith
              · rw [InTri2D, leafEdges_210]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨254, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_254]; linarith
              · rw [leafVHi_254]; linarith
              · rw [InTri2D, leafEdges_254]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨257, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_257]; linarith
            · rw [leafVHi_257]; linarith
            · rw [InTri2D, leafEdges_257]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨261, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_261]; linarith
            · rw [leafVHi_261]; linarith
            · rw [InTri2D, leafEdges_261]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨263, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_263]; linarith
            · rw [leafVHi_263]; linarith
            · rw [InTri2D, leafEdges_263]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨211, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_211]; linarith
            · rw [leafVHi_211]; linarith
            · rw [InTri2D, leafEdges_211]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨224, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_224]; linarith
            · rw [leafVHi_224]; linarith
            · rw [InTri2D, leafEdges_224]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨212, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_212]; linarith
            · rw [leafVHi_212]; linarith
            · rw [InTri2D, leafEdges_212]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨213, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_213]; linarith
              · rw [leafVHi_213]; linarith
              · rw [InTri2D, leafEdges_213]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨214, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_214]; linarith
              · rw [leafVHi_214]; linarith
              · rw [InTri2D, leafEdges_214]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_16 {v p1 p2 : ℝ} (hva : ((35 : ℝ) / 64) ≤ v) (hvb : v ≤ ((9 : ℝ) / 16))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨157, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_157]; linarith
            · rw [leafVHi_157]; linarith
            · rw [InTri2D, leafEdges_157]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨165, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_165]; linarith
            · rw [leafVHi_165]; linarith
            · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨166, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_166]; linarith
            · rw [leafVHi_166]; linarith
            · rw [InTri2D, leafEdges_166]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨195, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_195]; linarith
            · rw [leafVHi_195]; linarith
            · rw [InTri2D, leafEdges_195]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨178, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_178]; linarith
            · rw [leafVHi_178]; linarith
            · rw [InTri2D, leafEdges_178]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨180, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_180]; linarith
            · rw [leafVHi_180]; linarith
            · rw [InTri2D, leafEdges_180]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨182, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_182]; linarith
              · rw [leafVHi_182]; linarith
              · rw [InTri2D, leafEdges_182]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨186, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_186]; linarith
              · rw [leafVHi_186]; linarith
              · rw [InTri2D, leafEdges_186]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨185, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_185]; linarith
            · rw [leafVHi_185]; linarith
            · rw [InTri2D, leafEdges_185]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨167, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_167]; linarith
            · rw [leafVHi_167]; linarith
            · rw [InTri2D, leafEdges_167]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨168, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_168]; linarith
            · rw [leafVHi_168]; linarith
            · rw [InTri2D, leafEdges_168]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨197, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_197]; linarith
            · rw [leafVHi_197]; linarith
            · rw [InTri2D, leafEdges_197]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨196, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_196]; linarith
            · rw [leafVHi_196]; linarith
            · rw [InTri2D, leafEdges_196]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-7 : ℝ) ≤ 0
            ·
              refine ⟨169, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_169]; linarith
              · rw [leafVHi_169]; linarith
              · rw [InTri2D, leafEdges_169]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨170, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_170]; linarith
              · rw [leafVHi_170]; linarith
              · rw [InTri2D, leafEdges_170]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨173, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_173]; linarith
            · rw [leafVHi_173]; linarith
            · rw [InTri2D, leafEdges_173]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨199, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_199]; linarith
          · rw [leafVHi_199]; linarith
          · rw [InTri2D, leafEdges_199]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨205, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_205]; linarith
            · rw [leafVHi_205]; linarith
            · rw [InTri2D, leafEdges_205]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
            ·
              by_cases hs6_7 : (16 : ℝ) * p1 + (32 : ℝ) * p2 + (-17 : ℝ) ≤ 0
              ·
                refine ⟨230, by omega, ?_, ?_, ?_⟩
                · rw [leafVLo_230]; linarith
                · rw [leafVHi_230]; linarith
                · rw [InTri2D, leafEdges_230]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
              ·
                refine ⟨232, by omega, ?_, ?_, ?_⟩
                · rw [leafVLo_232]; linarith
                · rw [leafVHi_232]; linarith
                · rw [InTri2D, leafEdges_232]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨234, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_234]; linarith
              · rw [leafVHi_234]; linarith
              · rw [InTri2D, leafEdges_234]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨235, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_235]; linarith
          · rw [leafVHi_235]; linarith
          · rw [InTri2D, leafEdges_235]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨207, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_207]; linarith
              · rw [leafVHi_207]; linarith
              · rw [InTri2D, leafEdges_207]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨241, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_241]; linarith
              · rw [leafVHi_241]; linarith
              · rw [InTri2D, leafEdges_241]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨208, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_208]; linarith
            · rw [leafVHi_208]; linarith
            · rw [InTri2D, leafEdges_208]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨244, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_244]; linarith
            · rw [leafVHi_244]; linarith
            · rw [InTri2D, leafEdges_244]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨247, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_247]; linarith
            · rw [leafVHi_247]; linarith
            · rw [InTri2D, leafEdges_247]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨210, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_210]; linarith
              · rw [leafVHi_210]; linarith
              · rw [InTri2D, leafEdges_210]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨254, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_254]; linarith
              · rw [leafVHi_254]; linarith
              · rw [InTri2D, leafEdges_254]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨257, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_257]; linarith
            · rw [leafVHi_257]; linarith
            · rw [InTri2D, leafEdges_257]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨261, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_261]; linarith
            · rw [leafVHi_261]; linarith
            · rw [InTri2D, leafEdges_261]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨263, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_263]; linarith
            · rw [leafVHi_263]; linarith
            · rw [InTri2D, leafEdges_263]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨211, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_211]; linarith
            · rw [leafVHi_211]; linarith
            · rw [InTri2D, leafEdges_211]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨224, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_224]; linarith
            · rw [leafVHi_224]; linarith
            · rw [InTri2D, leafEdges_224]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨212, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_212]; linarith
            · rw [leafVHi_212]; linarith
            · rw [InTri2D, leafEdges_212]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨213, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_213]; linarith
              · rw [leafVHi_213]; linarith
              · rw [InTri2D, leafEdges_213]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨214, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_214]; linarith
              · rw [leafVHi_214]; linarith
              · rw [InTri2D, leafEdges_214]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_17 {v p1 p2 : ℝ} (hva : ((9 : ℝ) / 16) ≤ v) (hvb : v ≤ ((37 : ℝ) / 64))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨157, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_157]; linarith
            · rw [leafVHi_157]; linarith
            · rw [InTri2D, leafEdges_157]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨165, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_165]; linarith
            · rw [leafVHi_165]; linarith
            · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨166, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_166]; linarith
            · rw [leafVHi_166]; linarith
            · rw [InTri2D, leafEdges_166]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨195, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_195]; linarith
            · rw [leafVHi_195]; linarith
            · rw [InTri2D, leafEdges_195]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨179, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_179]; linarith
            · rw [leafVHi_179]; linarith
            · rw [InTri2D, leafEdges_179]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨181, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_181]; linarith
            · rw [leafVHi_181]; linarith
            · rw [InTri2D, leafEdges_181]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨183, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_183]; linarith
              · rw [leafVHi_183]; linarith
              · rw [InTri2D, leafEdges_183]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨186, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_186]; linarith
              · rw [leafVHi_186]; linarith
              · rw [InTri2D, leafEdges_186]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨185, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_185]; linarith
            · rw [leafVHi_185]; linarith
            · rw [InTri2D, leafEdges_185]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨167, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_167]; linarith
            · rw [leafVHi_167]; linarith
            · rw [InTri2D, leafEdges_167]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨168, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_168]; linarith
            · rw [leafVHi_168]; linarith
            · rw [InTri2D, leafEdges_168]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨174, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_174]; linarith
          · rw [leafVHi_174]; linarith
          · rw [InTri2D, leafEdges_174]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨197, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_197]; linarith
            · rw [leafVHi_197]; linarith
            · rw [InTri2D, leafEdges_197]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨200, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_200]; linarith
            · rw [leafVHi_200]; linarith
            · rw [InTri2D, leafEdges_200]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨196, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_196]; linarith
          · rw [leafVHi_196]; linarith
          · rw [InTri2D, leafEdges_196]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨206, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_206]; linarith
            · rw [leafVHi_206]; linarith
            · rw [InTri2D, leafEdges_206]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨236, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_236]; linarith
            · rw [leafVHi_236]; linarith
            · rw [InTri2D, leafEdges_236]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨237, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_237]; linarith
            · rw [leafVHi_237]; linarith
            · rw [InTri2D, leafEdges_237]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨238, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_238]; linarith
            · rw [leafVHi_238]; linarith
            · rw [InTri2D, leafEdges_238]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨207, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_207]; linarith
              · rw [leafVHi_207]; linarith
              · rw [InTri2D, leafEdges_207]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨242, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_242]; linarith
              · rw [leafVHi_242]; linarith
              · rw [InTri2D, leafEdges_242]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨208, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_208]; linarith
            · rw [leafVHi_208]; linarith
            · rw [InTri2D, leafEdges_208]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨245, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_245]; linarith
            · rw [leafVHi_245]; linarith
            · rw [InTri2D, leafEdges_245]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-11 : ℝ) ≤ 0
            ·
              refine ⟨248, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_248]; linarith
              · rw [leafVHi_248]; linarith
              · rw [InTri2D, leafEdges_248]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨250, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_250]; linarith
              · rw [leafVHi_250]; linarith
              · rw [InTri2D, leafEdges_250]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨210, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_210]; linarith
              · rw [leafVHi_210]; linarith
              · rw [InTri2D, leafEdges_210]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨254, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_254]; linarith
              · rw [leafVHi_254]; linarith
              · rw [InTri2D, leafEdges_254]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨258, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_258]; linarith
            · rw [leafVHi_258]; linarith
            · rw [InTri2D, leafEdges_258]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨262, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_262]; linarith
            · rw [leafVHi_262]; linarith
            · rw [InTri2D, leafEdges_262]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨264, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_264]; linarith
            · rw [leafVHi_264]; linarith
            · rw [InTri2D, leafEdges_264]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨211, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_211]; linarith
            · rw [leafVHi_211]; linarith
            · rw [InTri2D, leafEdges_211]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨224, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_224]; linarith
            · rw [leafVHi_224]; linarith
            · rw [InTri2D, leafEdges_224]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨212, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_212]; linarith
            · rw [leafVHi_212]; linarith
            · rw [InTri2D, leafEdges_212]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨213, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_213]; linarith
              · rw [leafVHi_213]; linarith
              · rw [InTri2D, leafEdges_213]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨214, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_214]; linarith
              · rw [leafVHi_214]; linarith
              · rw [InTri2D, leafEdges_214]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_18 {v p1 p2 : ℝ} (hva : ((37 : ℝ) / 64) ≤ v) (hvb : v ≤ ((19 : ℝ) / 32))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨157, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_157]; linarith
            · rw [leafVHi_157]; linarith
            · rw [InTri2D, leafEdges_157]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨165, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_165]; linarith
            · rw [leafVHi_165]; linarith
            · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨166, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_166]; linarith
            · rw [leafVHi_166]; linarith
            · rw [InTri2D, leafEdges_166]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨195, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_195]; linarith
            · rw [leafVHi_195]; linarith
            · rw [InTri2D, leafEdges_195]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨179, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_179]; linarith
            · rw [leafVHi_179]; linarith
            · rw [InTri2D, leafEdges_179]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨181, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_181]; linarith
            · rw [leafVHi_181]; linarith
            · rw [InTri2D, leafEdges_181]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨183, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_183]; linarith
              · rw [leafVHi_183]; linarith
              · rw [InTri2D, leafEdges_183]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨186, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_186]; linarith
              · rw [leafVHi_186]; linarith
              · rw [InTri2D, leafEdges_186]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨185, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_185]; linarith
            · rw [leafVHi_185]; linarith
            · rw [InTri2D, leafEdges_185]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨167, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_167]; linarith
            · rw [leafVHi_167]; linarith
            · rw [InTri2D, leafEdges_167]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨168, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_168]; linarith
            · rw [leafVHi_168]; linarith
            · rw [InTri2D, leafEdges_168]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨174, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_174]; linarith
          · rw [leafVHi_174]; linarith
          · rw [InTri2D, leafEdges_174]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨197, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_197]; linarith
            · rw [leafVHi_197]; linarith
            · rw [InTri2D, leafEdges_197]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨200, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_200]; linarith
            · rw [leafVHi_200]; linarith
            · rw [InTri2D, leafEdges_200]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨196, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_196]; linarith
          · rw [leafVHi_196]; linarith
          · rw [InTri2D, leafEdges_196]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨206, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_206]; linarith
            · rw [leafVHi_206]; linarith
            · rw [InTri2D, leafEdges_206]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨236, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_236]; linarith
            · rw [leafVHi_236]; linarith
            · rw [InTri2D, leafEdges_236]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨237, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_237]; linarith
            · rw [leafVHi_237]; linarith
            · rw [InTri2D, leafEdges_237]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨239, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_239]; linarith
            · rw [leafVHi_239]; linarith
            · rw [InTri2D, leafEdges_239]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨207, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_207]; linarith
              · rw [leafVHi_207]; linarith
              · rw [InTri2D, leafEdges_207]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨242, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_242]; linarith
              · rw [leafVHi_242]; linarith
              · rw [InTri2D, leafEdges_242]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨208, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_208]; linarith
            · rw [leafVHi_208]; linarith
            · rw [InTri2D, leafEdges_208]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨245, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_245]; linarith
            · rw [leafVHi_245]; linarith
            · rw [InTri2D, leafEdges_245]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-11 : ℝ) ≤ 0
            ·
              refine ⟨248, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_248]; linarith
              · rw [leafVHi_248]; linarith
              · rw [InTri2D, leafEdges_248]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨250, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_250]; linarith
              · rw [leafVHi_250]; linarith
              · rw [InTri2D, leafEdges_250]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨210, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_210]; linarith
              · rw [leafVHi_210]; linarith
              · rw [InTri2D, leafEdges_210]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨254, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_254]; linarith
              · rw [leafVHi_254]; linarith
              · rw [InTri2D, leafEdges_254]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨258, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_258]; linarith
            · rw [leafVHi_258]; linarith
            · rw [InTri2D, leafEdges_258]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨262, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_262]; linarith
            · rw [leafVHi_262]; linarith
            · rw [InTri2D, leafEdges_262]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨264, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_264]; linarith
            · rw [leafVHi_264]; linarith
            · rw [InTri2D, leafEdges_264]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨211, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_211]; linarith
            · rw [leafVHi_211]; linarith
            · rw [InTri2D, leafEdges_211]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨224, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_224]; linarith
            · rw [leafVHi_224]; linarith
            · rw [InTri2D, leafEdges_224]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨212, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_212]; linarith
            · rw [leafVHi_212]; linarith
            · rw [InTri2D, leafEdges_212]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨213, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_213]; linarith
              · rw [leafVHi_213]; linarith
              · rw [InTri2D, leafEdges_213]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨214, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_214]; linarith
              · rw [leafVHi_214]; linarith
              · rw [InTri2D, leafEdges_214]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_19 {v p1 p2 : ℝ} (hva : ((19 : ℝ) / 32) ≤ v) (hvb : v ≤ ((5 : ℝ) / 8))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨157, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_157]; linarith
            · rw [leafVHi_157]; linarith
            · rw [InTri2D, leafEdges_157]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨165, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_165]; linarith
            · rw [leafVHi_165]; linarith
            · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨166, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_166]; linarith
            · rw [leafVHi_166]; linarith
            · rw [InTri2D, leafEdges_166]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨195, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_195]; linarith
            · rw [leafVHi_195]; linarith
            · rw [InTri2D, leafEdges_195]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (4 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨179, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_179]; linarith
            · rw [leafVHi_179]; linarith
            · rw [InTri2D, leafEdges_179]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨181, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_181]; linarith
            · rw [leafVHi_181]; linarith
            · rw [InTri2D, leafEdges_181]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
            ·
              refine ⟨183, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_183]; linarith
              · rw [leafVHi_183]; linarith
              · rw [InTri2D, leafEdges_183]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨186, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_186]; linarith
              · rw [leafVHi_186]; linarith
              · rw [InTri2D, leafEdges_186]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨185, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_185]; linarith
            · rw [leafVHi_185]; linarith
            · rw [InTri2D, leafEdges_185]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨167, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_167]; linarith
            · rw [leafVHi_167]; linarith
            · rw [InTri2D, leafEdges_167]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨168, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_168]; linarith
            · rw [leafVHi_168]; linarith
            · rw [InTri2D, leafEdges_168]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨174, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_174]; linarith
          · rw [leafVHi_174]; linarith
          · rw [InTri2D, leafEdges_174]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨197, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_197]; linarith
            · rw [leafVHi_197]; linarith
            · rw [InTri2D, leafEdges_197]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨200, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_200]; linarith
            · rw [leafVHi_200]; linarith
            · rw [InTri2D, leafEdges_200]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨196, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_196]; linarith
          · rw [leafVHi_196]; linarith
          · rw [InTri2D, leafEdges_196]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨206, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_206]; linarith
            · rw [leafVHi_206]; linarith
            · rw [InTri2D, leafEdges_206]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨236, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_236]; linarith
            · rw [leafVHi_236]; linarith
            · rw [InTri2D, leafEdges_236]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨237, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_237]; linarith
            · rw [leafVHi_237]; linarith
            · rw [InTri2D, leafEdges_237]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨240, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_240]; linarith
            · rw [leafVHi_240]; linarith
            · rw [InTri2D, leafEdges_240]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-1 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨207, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_207]; linarith
              · rw [leafVHi_207]; linarith
              · rw [InTri2D, leafEdges_207]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨243, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_243]; linarith
              · rw [leafVHi_243]; linarith
              · rw [InTri2D, leafEdges_243]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨208, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_208]; linarith
            · rw [leafVHi_208]; linarith
            · rw [InTri2D, leafEdges_208]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
          ·
            refine ⟨246, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_246]; linarith
            · rw [leafVHi_246]; linarith
            · rw [InTri2D, leafEdges_246]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-11 : ℝ) ≤ 0
            ·
              refine ⟨249, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_249]; linarith
              · rw [leafVHi_249]; linarith
              · rw [InTri2D, leafEdges_249]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨250, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_250]; linarith
              · rw [leafVHi_250]; linarith
              · rw [InTri2D, leafEdges_250]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨210, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_210]; linarith
              · rw [leafVHi_210]; linarith
              · rw [InTri2D, leafEdges_210]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨254, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_254]; linarith
              · rw [leafVHi_254]; linarith
              · rw [InTri2D, leafEdges_254]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨258, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_258]; linarith
            · rw [leafVHi_258]; linarith
            · rw [InTri2D, leafEdges_258]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨262, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_262]; linarith
            · rw [leafVHi_262]; linarith
            · rw [InTri2D, leafEdges_262]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨264, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_264]; linarith
            · rw [leafVHi_264]; linarith
            · rw [InTri2D, leafEdges_264]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨211, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_211]; linarith
            · rw [leafVHi_211]; linarith
            · rw [InTri2D, leafEdges_211]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨224, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_224]; linarith
            · rw [leafVHi_224]; linarith
            · rw [InTri2D, leafEdges_224]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (24 : ℝ) * p2 + (-9 : ℝ) ≤ 0
          ·
            refine ⟨212, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_212]; linarith
            · rw [leafVHi_212]; linarith
            · rw [InTri2D, leafEdges_212]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            by_cases hs5_6 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨213, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_213]; linarith
              · rw [leafVHi_213]; linarith
              · rw [InTri2D, leafEdges_213]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨214, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_214]; linarith
              · rw [leafVHi_214]; linarith
              · rw [InTri2D, leafEdges_214]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_20 {v p1 p2 : ℝ} (hva : ((5 : ℝ) / 8) ≤ v) (hvb : v ≤ ((11 : ℝ) / 16))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨157, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_157]; linarith
            · rw [leafVHi_157]; linarith
            · rw [InTri2D, leafEdges_157]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨165, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_165]; linarith
            · rw [leafVHi_165]; linarith
            · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨166, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_166]; linarith
            · rw [leafVHi_166]; linarith
            · rw [InTri2D, leafEdges_166]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨195, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_195]; linarith
            · rw [leafVHi_195]; linarith
            · rw [InTri2D, leafEdges_195]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨184, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_184]; linarith
          · rw [leafVHi_184]; linarith
          · rw [InTri2D, leafEdges_184]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨194, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_194]; linarith
            · rw [leafVHi_194]; linarith
            · rw [InTri2D, leafEdges_194]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨215, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_215]; linarith
            · rw [leafVHi_215]; linarith
            · rw [InTri2D, leafEdges_215]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (-7 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨187, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_187]; linarith
            · rw [leafVHi_187]; linarith
            · rw [InTri2D, leafEdges_187]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨193, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_193]; linarith
            · rw [leafVHi_193]; linarith
            · rw [InTri2D, leafEdges_193]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨188, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_188]; linarith
          · rw [leafVHi_188]; linarith
          · rw [InTri2D, leafEdges_188]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨216, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_216]; linarith
          · rw [leafVHi_216]; linarith
          · rw [InTri2D, leafEdges_216]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨223, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_223]; linarith
          · rw [leafVHi_223]; linarith
          · rw [InTri2D, leafEdges_223]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨175, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_175]; linarith
          · rw [leafVHi_175]; linarith
          · rw [InTri2D, leafEdges_175]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨201, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_201]; linarith
          · rw [leafVHi_201]; linarith
          · rw [InTri2D, leafEdges_201]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨209, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_209]; linarith
            · rw [leafVHi_209]; linarith
            · rw [InTri2D, leafEdges_209]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨251, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_251]; linarith
            · rw [leafVHi_251]; linarith
            · rw [InTri2D, leafEdges_251]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨252, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_252]; linarith
          · rw [leafVHi_252]; linarith
          · rw [InTri2D, leafEdges_252]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨210, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_210]; linarith
            · rw [leafVHi_210]; linarith
            · rw [InTri2D, leafEdges_210]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨255, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_255]; linarith
            · rw [leafVHi_255]; linarith
            · rw [InTri2D, leafEdges_255]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨224, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_224]; linarith
          · rw [leafVHi_224]; linarith
          · rw [InTri2D, leafEdges_224]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨259, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_259]; linarith
          · rw [leafVHi_259]; linarith
          · rw [InTri2D, leafEdges_259]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨265, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_265]; linarith
            · rw [leafVHi_265]; linarith
            · rw [InTri2D, leafEdges_265]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨267, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_267]; linarith
            · rw [leafVHi_267]; linarith
            · rw [InTri2D, leafEdges_267]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_21 {v p1 p2 : ℝ} (hva : ((11 : ℝ) / 16) ≤ v) (hvb : v ≤ ((23 : ℝ) / 32))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨157, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_157]; linarith
            · rw [leafVHi_157]; linarith
            · rw [InTri2D, leafEdges_157]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨165, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_165]; linarith
            · rw [leafVHi_165]; linarith
            · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨166, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_166]; linarith
            · rw [leafVHi_166]; linarith
            · rw [InTri2D, leafEdges_166]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨195, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_195]; linarith
            · rw [leafVHi_195]; linarith
            · rw [InTri2D, leafEdges_195]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨175, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_175]; linarith
          · rw [leafVHi_175]; linarith
          · rw [InTri2D, leafEdges_175]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨201, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_201]; linarith
          · rw [leafVHi_201]; linarith
          · rw [InTri2D, leafEdges_201]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨209, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_209]; linarith
            · rw [leafVHi_209]; linarith
            · rw [InTri2D, leafEdges_209]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨251, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_251]; linarith
            · rw [leafVHi_251]; linarith
            · rw [InTri2D, leafEdges_251]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨253, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_253]; linarith
          · rw [leafVHi_253]; linarith
          · rw [InTri2D, leafEdges_253]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨210, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_210]; linarith
              · rw [leafVHi_210]; linarith
              · rw [InTri2D, leafEdges_210]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨256, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_256]; linarith
              · rw [leafVHi_256]; linarith
              · rw [InTri2D, leafEdges_256]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨260, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_260]; linarith
            · rw [leafVHi_260]; linarith
            · rw [InTri2D, leafEdges_260]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨266, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_266]; linarith
            · rw [leafVHi_266]; linarith
            · rw [InTri2D, leafEdges_266]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨267, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_267]; linarith
            · rw [leafVHi_267]; linarith
            · rw [InTri2D, leafEdges_267]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨184, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_184]; linarith
            · rw [leafVHi_184]; linarith
            · rw [InTri2D, leafEdges_184]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨194, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_194]; linarith
            · rw [leafVHi_194]; linarith
            · rw [InTri2D, leafEdges_194]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨187, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_187]; linarith
          · rw [leafVHi_187]; linarith
          · rw [InTri2D, leafEdges_187]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-15 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨193, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_193]; linarith
            · rw [leafVHi_193]; linarith
            · rw [InTri2D, leafEdges_193]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨189, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_189]; linarith
            · rw [leafVHi_189]; linarith
            · rw [InTri2D, leafEdges_189]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨190, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_190]; linarith
          · rw [leafVHi_190]; linarith
          · rw [InTri2D, leafEdges_190]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (-7 : ℝ) ≤ 0
        ·
          refine ⟨217, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_217]; linarith
          · rw [leafVHi_217]; linarith
          · rw [InTri2D, leafEdges_217]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨218, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_218]; linarith
            · rw [leafVHi_218]; linarith
            · rw [InTri2D, leafEdges_218]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨222, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_222]; linarith
            · rw [leafVHi_222]; linarith
            · rw [InTri2D, leafEdges_222]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨215, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_215]; linarith
            · rw [leafVHi_215]; linarith
            · rw [InTri2D, leafEdges_215]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨223, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_223]; linarith
            · rw [leafVHi_223]; linarith
            · rw [InTri2D, leafEdges_223]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨224, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_224]; linarith
          · rw [leafVHi_224]; linarith
          · rw [InTri2D, leafEdges_224]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_22 {v p1 p2 : ℝ} (hva : ((23 : ℝ) / 32) ≤ v) (hvb : v ≤ ((3 : ℝ) / 4))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨157, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_157]; linarith
            · rw [leafVHi_157]; linarith
            · rw [InTri2D, leafEdges_157]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨165, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_165]; linarith
            · rw [leafVHi_165]; linarith
            · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨166, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_166]; linarith
            · rw [leafVHi_166]; linarith
            · rw [InTri2D, leafEdges_166]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨195, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_195]; linarith
            · rw [leafVHi_195]; linarith
            · rw [InTri2D, leafEdges_195]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨175, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_175]; linarith
          · rw [leafVHi_175]; linarith
          · rw [InTri2D, leafEdges_175]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨201, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_201]; linarith
          · rw [leafVHi_201]; linarith
          · rw [InTri2D, leafEdges_201]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨209, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_209]; linarith
            · rw [leafVHi_209]; linarith
            · rw [InTri2D, leafEdges_209]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨251, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_251]; linarith
            · rw [leafVHi_251]; linarith
            · rw [InTri2D, leafEdges_251]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨253, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_253]; linarith
          · rw [leafVHi_253]; linarith
          · rw [InTri2D, leafEdges_253]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            by_cases hs5_6 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
            ·
              refine ⟨210, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_210]; linarith
              · rw [leafVHi_210]; linarith
              · rw [InTri2D, leafEdges_210]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
            ·
              refine ⟨256, by omega, ?_, ?_, ?_⟩
              · rw [leafVLo_256]; linarith
              · rw [leafVHi_256]; linarith
              · rw [InTri2D, leafEdges_256]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨260, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_260]; linarith
            · rw [leafVHi_260]; linarith
            · rw [InTri2D, leafEdges_260]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨266, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_266]; linarith
            · rw [leafVHi_266]; linarith
            · rw [InTri2D, leafEdges_266]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨267, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_267]; linarith
            · rw [leafVHi_267]; linarith
            · rw [InTri2D, leafEdges_267]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (8 : ℝ) * p1 + (-7 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
          ·
            refine ⟨184, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_184]; linarith
            · rw [leafVHi_184]; linarith
            · rw [InTri2D, leafEdges_184]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨194, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_194]; linarith
            · rw [leafVHi_194]; linarith
            · rw [InTri2D, leafEdges_194]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨215, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_215]; linarith
            · rw [leafVHi_215]; linarith
            · rw [InTri2D, leafEdges_215]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨224, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_224]; linarith
            · rw [leafVHi_224]; linarith
            · rw [InTri2D, leafEdges_224]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
          ·
            refine ⟨187, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_187]; linarith
            · rw [leafVHi_187]; linarith
            · rw [InTri2D, leafEdges_187]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨193, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_193]; linarith
            · rw [leafVHi_193]; linarith
            · rw [InTri2D, leafEdges_193]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨217, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_217]; linarith
            · rw [leafVHi_217]; linarith
            · rw [InTri2D, leafEdges_217]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨223, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_223]; linarith
            · rw [leafVHi_223]; linarith
            · rw [InTri2D, leafEdges_223]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (16 : ℝ) * p1 + (-15 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-15 : ℝ) ≤ 0
          ·
            refine ⟨189, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_189]; linarith
            · rw [leafVHi_189]; linarith
            · rw [InTri2D, leafEdges_189]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨192, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_192]; linarith
            · rw [leafVHi_192]; linarith
            · rw [InTri2D, leafEdges_192]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨219, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_219]; linarith
            · rw [leafVHi_219]; linarith
            · rw [InTri2D, leafEdges_219]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨222, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_222]; linarith
            · rw [leafVHi_222]; linarith
            · rw [InTri2D, leafEdges_222]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (32 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          by_cases hs4_5 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨191, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_191]; linarith
            · rw [leafVHi_191]; linarith
            · rw [InTri2D, leafEdges_191]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨220, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_220]; linarith
            · rw [leafVHi_220]; linarith
            · rw [InTri2D, leafEdges_220]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨221, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_221]; linarith
          · rw [leafVHi_221]; linarith
          · rw [InTri2D, leafEdges_221]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_23 {v p1 p2 : ℝ} (hva : ((3 : ℝ) / 4) ≤ v) (hvb : v ≤ ((7 : ℝ) / 8))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨158, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_158]; linarith
          · rw [leafVHi_158]; linarith
          · rw [InTri2D, leafEdges_158]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨163, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_163]; linarith
          · rw [leafVHi_163]; linarith
          · rw [InTri2D, leafEdges_163]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨164, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_164]; linarith
          · rw [leafVHi_164]; linarith
          · rw [InTri2D, leafEdges_164]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨165, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_165]; linarith
          · rw [leafVHi_165]; linarith
          · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨176, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_176]; linarith
          · rw [leafVHi_176]; linarith
          · rw [InTri2D, leafEdges_176]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨203, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_203]; linarith
          · rw [leafVHi_203]; linarith
          · rw [InTri2D, leafEdges_203]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        refine ⟨202, by omega, ?_, ?_, ?_⟩
        · rw [leafVLo_202]; linarith
        · rw [leafVHi_202]; linarith
        · rw [InTri2D, leafEdges_202]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          refine ⟨226, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_226]; linarith
          · rw [leafVHi_226]; linarith
          · rw [InTri2D, leafEdges_226]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨227, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_227]; linarith
          · rw [leafVHi_227]; linarith
          · rw [InTri2D, leafEdges_227]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨225, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_225]; linarith
          · rw [leafVHi_225]; linarith
          · rw [InTri2D, leafEdges_225]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨228, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_228]; linarith
          · rw [leafVHi_228]; linarith
          · rw [InTri2D, leafEdges_228]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨268, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_268]; linarith
          · rw [leafVHi_268]; linarith
          · rw [InTri2D, leafEdges_268]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨269, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_269]; linarith
          · rw [leafVHi_269]; linarith
          · rw [InTri2D, leafEdges_269]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-7 : ℝ) ≤ 0
        ·
          refine ⟨270, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_270]; linarith
          · rw [leafVHi_270]; linarith
          · rw [InTri2D, leafEdges_270]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨271, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_271]; linarith
          · rw [leafVHi_271]; linarith
          · rw [InTri2D, leafEdges_271]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

private theorem cover_slab_24 {v p1 p2 : ℝ} (hva : ((7 : ℝ) / 8) ≤ v) (hvb : v ≤ (1 : ℝ))
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hs0_1 : (2 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
  ·
    by_cases hs1_2 : (8 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (16 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (16 : ℝ) * p1 + (32 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨159, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_159]; linarith
          · rw [leafVHi_159]; linarith
          · rw [InTri2D, leafEdges_159]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨160, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_160]; linarith
          · rw [leafVHi_160]; linarith
          · rw [InTri2D, leafEdges_160]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (8 : ℝ) * p1 + (16 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨161, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_161]; linarith
          · rw [leafVHi_161]; linarith
          · rw [InTri2D, leafEdges_161]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨162, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_162]; linarith
          · rw [leafVHi_162]; linarith
          · rw [InTri2D, leafEdges_162]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (4 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (8 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨163, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_163]; linarith
          · rw [leafVHi_163]; linarith
          · rw [InTri2D, leafEdges_163]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨164, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_164]; linarith
          · rw [leafVHi_164]; linarith
          · rw [InTri2D, leafEdges_164]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨165, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_165]; linarith
          · rw [leafVHi_165]; linarith
          · rw [InTri2D, leafEdges_165]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨176, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_176]; linarith
          · rw [leafVHi_176]; linarith
          · rw [InTri2D, leafEdges_176]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
  ·
    by_cases hs1_2 : (2 : ℝ) * p1 + (6 : ℝ) * p2 + (-3 : ℝ) ≤ 0
    ·
      by_cases hs2_3 : (1 : ℝ) * p1 + (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p1 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨203, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_203]; linarith
          · rw [leafVHi_203]; linarith
          · rw [InTri2D, leafEdges_203]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨202, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_202]; linarith
          · rw [leafVHi_202]; linarith
          · rw [InTri2D, leafEdges_202]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p1 + (12 : ℝ) * p2 + (-5 : ℝ) ≤ 0
        ·
          refine ⟨226, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_226]; linarith
          · rw [leafVHi_226]; linarith
          · rw [InTri2D, leafEdges_226]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          by_cases hs4_5 : (4 : ℝ) * p2 + (-1 : ℝ) ≤ 0
          ·
            refine ⟨227, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_227]; linarith
            · rw [leafVHi_227]; linarith
            · rw [InTri2D, leafEdges_227]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
          ·
            refine ⟨225, by omega, ?_, ?_, ?_⟩
            · rw [leafVLo_225]; linarith
            · rw [leafVHi_225]; linarith
            · rw [InTri2D, leafEdges_225]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
    ·
      by_cases hs2_3 : (2 : ℝ) * p1 + (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
      ·
        by_cases hs3_4 : (2 : ℝ) * p2 + (-1 : ℝ) ≤ 0
        ·
          refine ⟨228, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_228]; linarith
          · rw [leafVHi_228]; linarith
          · rw [InTri2D, leafEdges_228]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨268, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_268]; linarith
          · rw [leafVHi_268]; linarith
          · rw [InTri2D, leafEdges_268]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
      ·
        by_cases hs3_4 : (4 : ℝ) * p2 + (-3 : ℝ) ≤ 0
        ·
          refine ⟨269, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_269]; linarith
          · rw [leafVHi_269]; linarith
          · rw [InTri2D, leafEdges_269]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩
        ·
          refine ⟨272, by omega, ?_, ?_, ?_⟩
          · rw [leafVLo_272]; linarith
          · rw [leafVHi_272]; linarith
          · rw [InTri2D, leafEdges_272]; dsimp only; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; refine ⟨by linarith, by linarith, by linarith⟩

theorem chart1_find_leaf {v p1 p2 : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp12 : p1 + p2 ≤ 1) :
    ∃ i : Nat, i < 273 ∧ leafVLo i ≤ v ∧ v ≤ leafVHi i ∧ InTri2D (leafEdges i) p1 p2 := by
  by_cases hv_00 : v ≤ ((1 : ℝ) / 8)
  · exact cover_slab_00 (by linarith) hv_00 hp1 hp2 hp12
  by_cases hv_01 : v ≤ ((3 : ℝ) / 16)
  · exact cover_slab_01 (by linarith) hv_01 hp1 hp2 hp12
  by_cases hv_02 : v ≤ ((7 : ℝ) / 32)
  · exact cover_slab_02 (by linarith) hv_02 hp1 hp2 hp12
  by_cases hv_03 : v ≤ ((1 : ℝ) / 4)
  · exact cover_slab_03 (by linarith) hv_03 hp1 hp2 hp12
  by_cases hv_04 : v ≤ ((9 : ℝ) / 32)
  · exact cover_slab_04 (by linarith) hv_04 hp1 hp2 hp12
  by_cases hv_05 : v ≤ ((5 : ℝ) / 16)
  · exact cover_slab_05 (by linarith) hv_05 hp1 hp2 hp12
  by_cases hv_06 : v ≤ ((11 : ℝ) / 32)
  · exact cover_slab_06 (by linarith) hv_06 hp1 hp2 hp12
  by_cases hv_07 : v ≤ ((45 : ℝ) / 128)
  · exact cover_slab_07 (by linarith) hv_07 hp1 hp2 hp12
  by_cases hv_08 : v ≤ ((23 : ℝ) / 64)
  · exact cover_slab_08 (by linarith) hv_08 hp1 hp2 hp12
  by_cases hv_09 : v ≤ ((3 : ℝ) / 8)
  · exact cover_slab_09 (by linarith) hv_09 hp1 hp2 hp12
  by_cases hv_10 : v ≤ ((7 : ℝ) / 16)
  · exact cover_slab_10 (by linarith) hv_10 hp1 hp2 hp12
  by_cases hv_11 : v ≤ ((15 : ℝ) / 32)
  · exact cover_slab_11 (by linarith) hv_11 hp1 hp2 hp12
  by_cases hv_12 : v ≤ ((1 : ℝ) / 2)
  · exact cover_slab_12 (by linarith) hv_12 hp1 hp2 hp12
  by_cases hv_13 : v ≤ ((33 : ℝ) / 64)
  · exact cover_slab_13 (by linarith) hv_13 hp1 hp2 hp12
  by_cases hv_14 : v ≤ ((17 : ℝ) / 32)
  · exact cover_slab_14 (by linarith) hv_14 hp1 hp2 hp12
  by_cases hv_15 : v ≤ ((35 : ℝ) / 64)
  · exact cover_slab_15 (by linarith) hv_15 hp1 hp2 hp12
  by_cases hv_16 : v ≤ ((9 : ℝ) / 16)
  · exact cover_slab_16 (by linarith) hv_16 hp1 hp2 hp12
  by_cases hv_17 : v ≤ ((37 : ℝ) / 64)
  · exact cover_slab_17 (by linarith) hv_17 hp1 hp2 hp12
  by_cases hv_18 : v ≤ ((19 : ℝ) / 32)
  · exact cover_slab_18 (by linarith) hv_18 hp1 hp2 hp12
  by_cases hv_19 : v ≤ ((5 : ℝ) / 8)
  · exact cover_slab_19 (by linarith) hv_19 hp1 hp2 hp12
  by_cases hv_20 : v ≤ ((11 : ℝ) / 16)
  · exact cover_slab_20 (by linarith) hv_20 hp1 hp2 hp12
  by_cases hv_21 : v ≤ ((23 : ℝ) / 32)
  · exact cover_slab_21 (by linarith) hv_21 hp1 hp2 hp12
  by_cases hv_22 : v ≤ ((3 : ℝ) / 4)
  · exact cover_slab_22 (by linarith) hv_22 hp1 hp2 hp12
  by_cases hv_23 : v ≤ ((7 : ℝ) / 8)
  · exact cover_slab_23 (by linarith) hv_23 hp1 hp2 hp12
  exact cover_slab_24 (by linarith) hv1 hp1 hp2 hp12

end Tet
