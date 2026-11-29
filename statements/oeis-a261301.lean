import Mathlib

/-!
# OEIS A261301: a(n+1) = abs(a(n) - gcd(a(n), n)), a(1) = 1

Source: https://oeis.org/A261301
Credit: Sudharsan Rajendiran

A261301 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), n)|`. It is conjectured (cf. A186253)
that a(n) = 0 implies that n is prime.

Conventions: offset 1; `a 0 = 0` is a junk value. The absolute value is taken via `Int.natAbs`
of the integer difference; it matters only when `a(n) = 0`, where `gcd(0, m) = m` gives
`a(n+1) = n`. The definition reproduces the listed data, and the conjecture was checked
numerically for `n < 300000`.
-/

namespace OMA.S_oeis_a261301

/-- A261301(n) (offset 1): `a(1) = 1`, `a(n+1) = |a(n) - gcd(a(n), n)|`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => Int.natAbs ((a (n + 1) : ℤ) - (Nat.gcd (a (n + 1)) (n + 1) : ℤ))

theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → n.Prime := by
  sorry

end OMA.S_oeis_a261301
