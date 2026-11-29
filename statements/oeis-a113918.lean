import Mathlib

/-!
# OEIS A113918: zero-split squaring closure of {2} in base n

Source: https://oeis.org/A113918
Credit: Sudharsan Rajendiran

For a base `b`, let `f_b(x)` be the set of numbers left after writing `x^2` in base `b` and
splitting it at its zero digits (for example `f_10(29648) = {4, 39, 879}` since
`29648^2 = 879003904`). Starting from `{2}` and repeatedly adding `f_b(x)` for every element `x`,
A113918(n) is the cardinality of the resulting set `Image_n^inf({2})` in base `n`. The entry
conjectures that `a(n)` is finite for all `n`, i.e. that this set is finite for every base `n ≥ 2`
(the offset of A113918 is 2).

Conventions: `Nat.digits b (x^2)` is the little-endian digit list; splitting it at the digit `0`
(`List.splitOn 0`) and discarding empty pieces gives the pieces, each read back with
`Nat.ofDigits b` (reading little-endian pieces this way gives the same numbers as reading the
big-endian pieces). `step b k` is the set after `k` rounds, and the closure is their union.
-/

namespace OMA.S_oeis_a113918

/-- `f_b(x)`: the numbers obtained by splitting the base-`b` representation of `x^2` at its zero
digits. -/
def zeroSplit (b x : ℕ) : List ℕ :=
  (((Nat.digits b (x ^ 2)).splitOn 0).filter fun l => l ≠ []).map (Nat.ofDigits b)

/-- The set obtained from `{2}` after `k` rounds of adding `f_b(x)` for all elements `x`. -/
def step (b : ℕ) : ℕ → Set ℕ
  | 0 => {2}
  | k + 1 => step b k ∪ {y | ∃ x ∈ step b k, y ∈ zeroSplit b x}

/-- `Image_b^inf({2})`: the closure of `{2}` under zero-split squaring in base `b`. -/
def closure (b : ℕ) : Set ℕ :=
  ⋃ k, step b k

theorem main : ∀ n : ℕ, 2 ≤ n → (closure n).Finite := by
  sorry

end OMA.S_oeis_a113918
