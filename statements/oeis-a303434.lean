import Mathlib

/-!
# OEIS A303434: Numbers of the form x(3x-1)/2 + 3^y -- every n > 1 is a sum of two of them

Source: https://oeis.org/A303434
Credit: Sudharsan Rajendiran

A303434 (Zhi-Wei Sun, Apr 23 2018) lists the numbers of the form `x(3x-1)/2 + 3^y` with `x` and
`y` nonnegative integers (data: 1, 2, 3, 4, 6, 8, 9, 10, 13, 14, ...). The entry states that the
author's conjecture in A303401 has the following equivalent version: each integer `n > 1` can be
written as the sum of two terms of the current sequence (verified for `n = 2..7*10^6`).

Conventions: `x(3x-1)/2` is the pentagonal number, computed in `ℕ` (exact, as `x(3x-1)` is even,
and `0` for `x = 0`). The two terms may be equal (e.g. `2 = 1 + 1`).
-/

namespace OMA.S_oeis_a303434

/-- `m` is a term of A303434: `m = x(3x-1)/2 + 3^y` for some natural numbers `x, y`. -/
def IsTerm (m : ℕ) : Prop := ∃ x y : ℕ, m = x * (3 * x - 1) / 2 + 3 ^ y

theorem main : ∀ n : ℕ, 1 < n → ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ n = s + t := by
  sorry

end OMA.S_oeis_a303434
