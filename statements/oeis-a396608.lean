import Mathlib

/-!
# OEIS A396608: Distinct positive integers on a square spiral with no diagonally adjacent 1 bits

Source: https://oeis.org/A396608
Credit: Sudharsan Rajendiran

A396608 is the lexicographically earliest sequence of distinct positive integers whose binary values,
when written on a square spiral, one bit per square, high order bits first, contain no pair of 1
bits that are diagonally adjacent. As explained in the entry, after a(1) = 1, each next term
is the least unused positive integer such that its bits create no 1 bit diagonally adjacent to an
earlier 1 bit (including earlier 1 bits of the term itself), and such that the square right after the
end of the term is not diagonally adjacent to any 1 bit (as the next term must begin with a 1 bit).
The OEIS entry conjectures that the sequence contains all positive integers.

Conventions: `cells k` lists the squares of the spiral visited so far, newest first; the spiral starts
at the origin, steps to `(1, 0)`, and then always turns left when the square to its left is unvisited
and goes straight otherwise. Diagonal adjacency is invariant under rotations and reflections, so the
orientation of the spiral does not matter. Square number `i` (from 0) holds the `i`-th bit of the
concatenated binary expansions; the binary expansion of `m` is `(Nat.digits 2 m).reverse`
(high order bits first), and `0` is written as the single bit `0`. We follow the construction rule
stated in the entry (with its one-square lookahead). `state k` holds the first `k + 1` terms
(newest first) and the bit string written so far. The definitions reproduce the listed data
(checked numerically).
-/

namespace OMA.S_oeis_a396608

/-- The first `k + 2` squares of the square spiral, newest first. -/
def cells : ℕ → List (ℤ × ℤ)
  | 0 => [(0, 0)]
  | 1 => [(1, 0), (0, 0)]
  | k + 2 =>
    let l := cells (k + 1)
    let p := l.headD (0, 0)
    let q := l.getD 1 (0, 0)
    let d : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)
    let c : ℤ × ℤ := (p.1 - d.2, p.2 + d.1)
    if c ∉ l then c :: l else (p.1 + d.1, p.2 + d.2) :: l

/-- The position of square number `i` of the spiral (square 0 is the origin). -/
def pos (i : ℕ) : ℤ × ℤ := (cells i).headD (0, 0)

/-- Diagonal adjacency of two squares. -/
def DiagAdj (p q : ℤ × ℤ) : Prop := |p.1 - q.1| = 1 ∧ |p.2 - q.2| = 1

/-- The binary digits of `m`, high order bits first (`0` is the single bit `0`). -/
def bits (m : ℕ) : List ℕ := if m = 0 then [0] else (Nat.digits 2 m).reverse

/-- No two 1 bits of the bit string `s` (bit `i` on square `i`) are diagonally adjacent. -/
def NoDiag (s : List ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j < s.length → s.getD i 0 = 1 → s.getD j 0 = 1 → ¬ DiagAdj (pos i) (pos j)

/-- The square right after the end of `s` is not diagonally adjacent to any 1 bit of `s`. -/
def NextFree (s : List ℕ) : Prop :=
  ∀ i : ℕ, i < s.length → s.getD i 0 = 1 → ¬ DiagAdj (pos i) (pos s.length)

/-- One step: append the least admissible unused term. -/
noncomputable def step (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let m := sInf {m : ℕ | 0 < m ∧ m ∉ st.1 ∧ NoDiag (st.2 ++ bits m) ∧ NextFree (st.2 ++ bits m)}
  (m :: st.1, st.2 ++ bits m)

/-- The first `k + 1` terms (newest first) and the bits written so far. -/
noncomputable def state : ℕ → List ℕ × List ℕ
  | 0 => ([1], bits 1)
  | k + 1 => step (state k)

/-- A396608(n) for `n ≥ 1` (offset 1; `a 0` duplicates `a 1` and is outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (state (n - 1)).1.headD 0

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a396608
