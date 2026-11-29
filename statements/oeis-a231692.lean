import Mathlib

/-!
# OEIS A231692: a fractional analog of Recaman's sequence

Source: https://oeis.org/A231692
Credit: Sudharsan Rajendiran

Define rationals by `f(0) = 0` and, for `n ≥ 1`, `f(n) = f(n-1) - 1/n` if that is `≥ 0`, otherwise
`f(n) = f(n-1) + 1/n`; A231692(n) is the numerator of `f(n)`. The OEIS page records the conjecture
that the terms of the sequence `f` are distinct (a proof by Don Reble, Nov 16 2013, is also given
there). We state: `f` is injective.

Conventions: `f` is defined over `ℚ` by the recursion above.
-/

namespace OMA.S_oeis_a231692

/-- The rational sequence `f(0) = 0`, `f(n) = f(n-1) - 1/n` if this is `≥ 0`, else `f(n-1) + 1/n`. -/
def f : ℕ → ℚ
  | 0 => 0
  | n + 1 => if 0 ≤ f n - 1 / ((n : ℚ) + 1) then f n - 1 / ((n : ℚ) + 1) else f n + 1 / ((n : ℚ) + 1)

/-- A231692(n): the numerator of `f(n)`. -/
def a (n : ℕ) : ℤ := (f n).num

theorem main : Function.Injective f := by
  sorry

end OMA.S_oeis_a231692
