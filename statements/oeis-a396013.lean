import Mathlib

/-!
# OEIS A396013: square spiral with each term sharing a factor with its Moore neighbors

Source: https://oeis.org/A396013
Credit: Sudharsan Rajendiran

A396013 (offset 1): `a(1) = 2`; for `n > 1`, `a(n)` is the smallest unused number placed on the
square spiral such that `a(n)` shares a factor with all existing numbers in its Moore neighborhood
(the eight surrounding cells). The entry records the conjecture that all numbers `≥ 2` eventually
appear. We state: every integer `m ≥ 2` occurs in the sequence.

Conventions: the spiral starts at `(0, 0)`; its moves come in runs of lengths `1, 1, 2, 2, 3, 3, ...`
in the directions east `(1, 0)`, south `(0, -1)`, west `(-1, 0)`, north `(0, 1)`, cyclically; the
entry draws the spiral turning the other way, but the Moore-neighbor relation is invariant under
rotations and reflections, so this does not change the sequence. `pos k` is the cell of the `k`-th
term (from `0`). `tab n` is the list of the first `n + 1` terms, starting from `[2]`: the next term is
the least `m ≥ 2` not yet used with `gcd(m, x) > 1` for every already placed term `x` in a cell at
Chebyshev (king-move) distance `1` from the new cell.
-/

namespace OMA.S_oeis_a396013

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
  sInf {m : ℕ | 2 ≤ m ∧ m ∉ L ∧
    ∀ j < L.length, Adj (pos j) (pos L.length) → 1 < Nat.gcd m (L.getD j 0)}

/-- The list of the first `n + 1` terms. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [2]
  | n + 1 => tab n ++ [next (tab n)]

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, m ∈ tab n := by
  sorry

end OMA.S_oeis_a396013
