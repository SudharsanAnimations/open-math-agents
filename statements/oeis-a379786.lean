import Mathlib

/-!
# OEIS A379786: a(n) = A379059(n) - 2n

Source: https://oeis.org/A379786
Credit: Sudharsan Rajendiran

A377091 is defined by `b(0) = 0`; thereafter `b(k)` is the least integer in absolute value not yet
in the sequence such that `|b(k-1) - b(k)|` is a square, with ties broken in favour of the positive
value. A379059(n) is the index of `n` in A377091, or `-1` if `n` does not appear there, and
A379786(n) = A379059(n) - 2n (offset 0).

Conjecture (N. J. A. Sloane, Jan 19 2025): for `n ≥ 10`, `|a(n)| < 2 sqrt(n)`; for `n ≥ 1000`,
`|a(n)| < 1.59 sqrt(n)`. We state both parts as a conjunction.

Conventions: integers are ordered by the key `0, 1, -1, 2, -2, ...` (least absolute value, positive
first), enumerated by `dec k`; `tab k` is the list `b(0), ..., b(k)`.
-/

namespace OMA.S_oeis_a379786

/-- The `k`-th integer in the order `0, 1, -1, 2, -2, 3, -3, ...`. -/
def dec (k : ℕ) : ℤ := if k % 2 = 1 then ((k + 1) / 2 : ℕ) else -((k / 2 : ℕ) : ℤ)

/-- The next term after the list `l`: the first integer in the order of `dec` that is not in `l`
and differs from the last term of `l` by a square. -/
noncomputable def next (l : List ℤ) : ℤ :=
  dec (sInf {k : ℕ | dec k ∉ l ∧ IsSquare (l.getLastD 0 - dec k).natAbs})

/-- The terms `b(0), ..., b(k)` of A377091. -/
noncomputable def tab : ℕ → List ℤ
  | 0 => [0]
  | k + 1 => tab k ++ [next (tab k)]

/-- A377091(k). -/
noncomputable def b (k : ℕ) : ℤ := (tab k).getD k 0

open Classical in
/-- A379059(n): the index of `n` in A377091, or `-1` if it does not appear. -/
noncomputable def idx (n : ℕ) : ℤ :=
  if h : ∃ k, b k = n then (Nat.find h : ℤ) else -1

/-- A379786(n) = A379059(n) - 2n. -/
noncomputable def a (n : ℕ) : ℤ := idx n - 2 * n

theorem main :
    (∀ n : ℕ, 10 ≤ n → (|a n| : ℝ) < 2 * Real.sqrt n) ∧
    (∀ n : ℕ, 1000 ≤ n → (|a n| : ℝ) < 1.59 * Real.sqrt n) := by
  sorry

end OMA.S_oeis_a379786
