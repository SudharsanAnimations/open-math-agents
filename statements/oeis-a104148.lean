import Mathlib

/-!
# OEIS A104148: distance from n^3 down to the nearest prime or square

Source: https://oeis.org/A104148
Credit: Sudharsan Rajendiran

A104148(n), for `n ≥ 2`, is the difference between `n^3` and the largest `m < n^3` with `m > 0` that
is either a prime or a perfect square. Charles R Greathouse IV (Jun 03 2013) gave the bound
`a(n) < 2 n^(3/2) - 1`; we state this bound for all `n ≥ 2`, as an inequality of real numbers.
(The further asymptotic remark `a(n) << log^2 n` is not formalized.)

Conventions: the largest such `m` is `Nat.findGreatest` over `m ≤ n^3 - 1`; for `n ≥ 2` the value
`m = 1` is a square, so the search always succeeds. `n^(3/2)` is the real power `(n : ℝ) ^ (3/2 : ℝ)`.
-/

namespace OMA.S_oeis_a104148

/-- The largest `m ≤ n^3 - 1` with `m > 0` that is a prime or a perfect square. -/
def prev (n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => 0 < m ∧ (m.Prime ∨ IsSquare m)) (n ^ 3 - 1)

/-- A104148(n): the difference between `n^3` and the largest positive `m < n^3` that is a prime or
a square. -/
def a (n : ℕ) : ℕ := n ^ 3 - prev n

theorem main : ∀ n : ℕ, 2 ≤ n → (a n : ℝ) < 2 * (n : ℝ) ^ ((3 : ℝ) / 2) - 1 := by
  sorry

end OMA.S_oeis_a104148
