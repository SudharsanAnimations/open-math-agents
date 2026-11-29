import Mathlib

/-!
# OEIS A261304: a(n+1) = abs(a(n) - gcd(a(n), 4n+3)), a(1) = 1

Source: https://oeis.org/A261304
Credit: Sudharsan Rajendiran

A261304 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 4n+3)|`. It is conjectured (cf. A186256)
that a(n) = 0 implies that 4n+3 = a(n+1) is prime.

Conventions: offset 1; `a 0 = 0` is a junk value. The absolute value is taken via `Int.natAbs`
of the integer difference; it matters only when `a(n) = 0`, where `gcd(0, m) = m` gives
`a(n+1) = 4n+3`. The definition reproduces the listed data, and the conjecture was checked
numerically for `n < 300000`.
-/

namespace OMA.S_oeis_a261304

/-- A261304(n) (offset 1): `a(1) = 1`, `a(n+1) = |a(n) - gcd(a(n), 4n+3)|`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => Int.natAbs ((a (n + 1) : ℤ) - (Nat.gcd (a (n + 1)) (4 * (n + 1) + 3) : ℤ))

theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → (4 * n + 3).Prime ∧ a (n + 1) = 4 * n + 3 := by
  sorry

end OMA.S_oeis_a261304
