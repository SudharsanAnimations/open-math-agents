import Mathlib

/-!
# OEIS A257339: clockwise spiral with each number coprime to its eight neighbors

Source: https://oeis.org/A257339
Credit: Sudharsan Rajendiran

A257339 (offset 1): arrange numbers in a single clockwise spiral so that each number is relatively
prime to its eight neighbors; start with 1 and always choose the smallest number which
has not yet appeared. The entry (N. J. A. Sloane, Apr 2015) records the conjecture that every number
appears. We state: every positive integer occurs in the sequence.

Conventions: the spiral starts at `(0, 0)`; its moves come in runs of lengths `1, 1, 2, 2, 3, 3, ...`
in the directions east `(1, 0)`, south `(0, -1)`, west `(-1, 0)`, north `(0, 1)`, cyclically (so the
cells are `(0,0), (1,0), (1,-1), (0,-1), (-1,-1), (-1,0), (-1,1), ...`; the eight-neighbor relation is
invariant under rotations and reflections, so the starting direction does not matter);
`pos k` is the cell of the `k`-th term (from `0`). `tab n` is the list of the first `n` terms: the
next term is the least positive `m` not yet used that is coprime to every already placed term in a
cell at Chebyshev (king-move) distance `1` from the new cell. Every term `a(n)` is `(tab n).getLast`.
-/

namespace OMA.S_oeis_a257339

/-- The direction of the `r`-th run of the spiral: east, south, west, north, cyclically. -/
def dir (r : ℕ) : ℤ × ℤ :=
  if r % 4 = 0 then (1, 0) else if r % 4 = 1 then (0, -1) else if r % 4 = 2 then (-1, 0) else (0, 1)

/-- The moves of the first `R` runs; run `r` has length `r / 2 + 1`. -/
def moves (R : ℕ) : List (ℤ × ℤ) :=
  (List.range R).flatMap fun r => List.replicate (r / 2 + 1) (dir r)

/-- The cell of the `k`-th term of the spiral (counting from `0`). -/
def pos (k : ℕ) : ℤ × ℤ := ((moves (2 * k + 2)).take k).sum

/-- Two cells are among each other's eight neighbors (king-move distance `1`). -/
def Adj (p q : ℤ × ℤ) : Prop := max (p.1 - q.1).natAbs (p.2 - q.2).natAbs = 1

/-- The next term after the list `L` of placed terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧
    ∀ j < L.length, Adj (pos j) (pos L.length) → Nat.Coprime m (L.getD j 0)}

/-- The list of the first `n` terms. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | n + 1 => tab n ++ [next (tab n)]

theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ∈ tab n := by
  sorry

end OMA.S_oeis_a257339
