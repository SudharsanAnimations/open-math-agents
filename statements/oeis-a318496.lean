import Mathlib

/-!
# OEIS A318496: coefficients of a scaled g.f. solving a second-order ODE

Source: https://oeis.org/A318496
Credit: Sudharsan Rajendiran

A318496 is defined by: the scaled g.f. `T(v) = Sum_{n>=0} a(n) (v/16)^n` satisfies
`15(189v - 80) T + d/dv(4v(27v - 5)(27v - 32) T') = 0` and `a(0) = 1`. Comparing coefficients, this is
equivalent to the recurrence given on the OEIS page,
`10n^2 a(n) - 3(333n^2 - 333n + 100) a(n-1) + 324(6n - 7)(6n - 5) a(n-2) = 0` (with `a(-1) = 0`), which
gives `a(1) = 30`. The OEIS page conjectures (tested up to `n = 10^6`) that `a(n) mod 30 = 0` for
`n > 0`. We state this: for every `n > 0`, `a(n)` is `30` times an integer.

Conventions: `a` is defined over `ℚ` by the recurrence above, `a(0) = 1`, `a(1) = 30`, and
`a(n+2) = (3(333(n+2)^2 - 333(n+2) + 100) a(n+1) - 324(6(n+2) - 7)(6(n+2) - 5) a(n)) / (10(n+2)^2)`.
-/

namespace OMA.S_oeis_a318496

/-- A318496(n), defined over `ℚ` by its recurrence. -/
def a : ℕ → ℚ
  | 0 => 1
  | 1 => 30
  | n + 2 =>
    (3 * (333 * ((n : ℚ) + 2) ^ 2 - 333 * ((n : ℚ) + 2) + 100) * a (n + 1) -
        324 * (6 * ((n : ℚ) + 2) - 7) * (6 * ((n : ℚ) + 2) - 5) * a n) / (10 * ((n : ℚ) + 2) ^ 2)

theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℤ, a n = 30 * m := by
  sorry

end OMA.S_oeis_a318496
