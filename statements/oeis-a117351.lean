import Mathlib

/-!
# OEIS A117351: positions of n in A082224

Source: https://oeis.org/A117351
Credit: Sudharsan Rajendiran

A117351(n) is where `n` appears in A082224, with A082224 read as a sequence (by antidiagonals,
alternately upwards and downwards) rather than as an array. A082224 is the square array `A(i, j)`
(`i, j ≥ 1`) where `A(i, j)` is the least positive integer not occurring earlier in the sequence
such that (1) if `j > 1`, the `j`-th partial sum of row `i` is prime, and (2) if `i > 1`, the `i`-th
partial sum of column `j` is composite (`A(1,1) = 1`). The entry conjectures that A117351 is a
permutation of the positive integers.

Conventions (following the PARI program of A082224): cells are visited antidiagonal by antidiagonal,
`s = i + j = 2, 3, 4, ...`; on antidiagonal `s` the cells are `(i, s - i)` for `i = 1, ..., s - 1`
when `s` is odd and `(s - i, i)` when `s` is even. `cell k` is the `k`-th visited cell (0-based).
Composite is read as not prime (the column partial sums are at least 2). `b n` is A082224(n)
(offset 1), and `a n = sInf {k | 1 ≤ k ∧ b k = n}`; if some `n` never appeared this would be `0`,
so the conjecture is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a117351

/-- The visited cells of the first `N` antidiagonals, in order. -/
def cellList (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun t =>
    (List.range (t + 1)).map fun i0 =>
      if (t + 2) % 2 = 1 then (i0 + 1, t + 2 - (i0 + 1)) else (t + 2 - (i0 + 1), i0 + 1)

/-- The `k`-th visited cell (0-based). -/
def cell (k : ℕ) : ℕ × ℕ :=
  (cellList (k + 1)).getD k (0, 0)

/-- The sum of the values (from `L`) in the cells before cell `k` that lie in the same row and to
its left. -/
def rowSum (k : ℕ) (L : List ℕ) : ℕ :=
  (((List.range k).filter (fun m => (cell m).1 = (cell k).1 ∧ (cell m).2 < (cell k).2)).map
    (fun m => L.getD m 0)).sum

/-- The sum of the values (from `L`) in the cells before cell `k` that lie in the same column and
above it. -/
def colSum (k : ℕ) (L : List ℕ) : ℕ :=
  (((List.range k).filter (fun m => (cell m).2 = (cell k).2 ∧ (cell m).1 < (cell k).1)).map
    (fun m => L.getD m 0)).sum

/-- The value placed in cell `k`, given the list `L` of values of cells `0, ..., k-1`. -/
noncomputable def next (k : ℕ) (L : List ℕ) : ℕ :=
  sInf {n | 0 < n ∧ n ∉ L ∧ (1 < (cell k).2 → (rowSum k L + n).Prime) ∧
    (1 < (cell k).1 → ¬ (colSum k L + n).Prime)}

/-- `vals k` is the list of values in cells `0, ..., k-1`. -/
noncomputable def vals : ℕ → List ℕ
  | 0 => []
  | k + 1 => vals k ++ [next k (vals k)]

/-- A082224(n), offset 1 (junk value `0` at `n = 0`). -/
noncomputable def b (n : ℕ) : ℕ :=
  (vals n).getD (n - 1) 0

/-- A117351(n): the position of `n` in A082224. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | 1 ≤ k ∧ b k = n}

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a117351
