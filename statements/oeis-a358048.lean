import Mathlib

/-!
# OEIS A358048: digit-sharing neighbors on a square spiral

Source: https://oeis.org/A358048
Credit: Sudharsan Rajendiran

A358048 is the lexicographically earliest sequence of distinct nonnegative integers placed on a
square spiral (a(0) at the center) such that every number shares a digit with each of its eight
surrounding neighbors. The entry conjectures that it is a permutation of the nonnegative
integers. Since every term is distinct by construction, we state that every nonnegative integer
occurs.

Conventions: the condition is symmetric between neighbors, so it is checked when the later of
two neighbors is placed: each new term is the least unused nonnegative integer sharing a decimal
digit with every already placed king-move neighbor (such a number always exists, e.g. a
concatenation of digits of the neighbors). This greedy process is the lexicographically earliest
sequence and reproduces the OEIS data. The decimal digits of 0 are taken to be [0]. The spiral
runs east, south, west, north with run lengths 1, 1, 2, 2, 3, 3, ...; the orientation does not
affect the neighbor relation between indices.
-/

namespace OMA.S_oeis_a358048

/-- The direction of the `r`-th run of the spiral: east, south, west, north, cyclically. -/
def dir (r : ℕ) : ℤ × ℤ :=
  if r % 4 = 0 then (1, 0) else if r % 4 = 1 then (0, -1) else if r % 4 = 2 then (-1, 0) else (0, 1)

/-- The moves of the first `R` runs; run `r` has length `r / 2 + 1`. -/
def moves (R : ℕ) : List (ℤ × ℤ) :=
  (List.range R).flatMap fun r => List.replicate (r / 2 + 1) (dir r)

/-- The cell of the `k`-th term of the spiral (counting from `0`). -/
def pos (k : ℕ) : ℤ × ℤ := ((moves (2 * k + 2)).take k).sum

/-- Two distinct cells are among each other's eight surrounding neighbors. -/
def King (p q : ℤ × ℤ) : Prop :=
  p ≠ q ∧ (p.1 - q.1).natAbs ≤ 1 ∧ (p.2 - q.2).natAbs ≤ 1

/-- The decimal digits of `x`, with the digits of 0 taken to be [0]. -/
def dg (x : ℕ) : List ℕ := if x = 0 then [0] else Nat.digits 10 x

/-- The next term after the list `L` of placed terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ L ∧
    ∀ j < L.length, King (pos j) (pos L.length) → ∃ d ∈ dg m, d ∈ dg (L.getD j 0)}

/-- The list of the first `n` terms a(0), ..., a(n-1). -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | n + 1 => tab n ++ [next (tab n)]

theorem main : ∀ m : ℕ, ∃ n : ℕ, m ∈ tab n := by
  sorry

end OMA.S_oeis_a358048
