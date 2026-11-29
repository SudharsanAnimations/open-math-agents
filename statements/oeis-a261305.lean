import Mathlib

/-!
# OEIS A261305: a(n+1) = abs(a(n) - gcd(a(n), 5n+4)), a(1) = 1

Source: https://oeis.org/A261305
Credit: Sudharsan Rajendiran

A261305 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 5n+4)|`. It is conjectured (cf. A186256)
that a(n) = 0 implies that 5n+4 = a(n+1) is prime for n > 2.

Conventions: offset 1; `a 0 = 0` is a junk value. The absolute value is taken via `Int.natAbs`
of the integer difference; it matters only when `a(n) = 0`, where `gcd(0, m) = m` gives
`a(n+1) = 5n+4`. The definition reproduces the listed data, and the conjecture was checked
numerically for `n < 300000`.
-/

namespace OMA.S_oeis_a261305

/-- A261305(n) (offset 1): `a(1) = 1`, `a(n+1) = |a(n) - gcd(a(n), 5n+4)|`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => Int.natAbs ((a (n + 1) : ℤ) - (Nat.gcd (a (n + 1)) (5 * (n + 1) + 4) : ℤ))

theorem main : ∀ n : ℕ, 2 < n → a n = 0 → (5 * n + 4).Prime ∧ a (n + 1) = 5 * n + 4 := by
  sorry

end OMA.S_oeis_a261305
