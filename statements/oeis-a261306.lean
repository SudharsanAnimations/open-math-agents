import Mathlib

/-!
# OEIS A261306: a(n+1) = abs(a(n) - gcd(a(n), 6n+5)), a(1) = 1

Source: https://oeis.org/A261306
Credit: Sudharsan Rajendiran

A261306 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 6n+5)|`. It is conjectured (cf. A186258)
that for all n, a(n) = 0 implies that a(n+1) = 6n+5 is prime.

Conventions: offset 1; `a 0 = 0` is a junk value. The absolute value is taken via `Int.natAbs`
of the integer difference; it matters only when `a(n) = 0`, where `gcd(0, m) = m` gives
`a(n+1) = 6n+5`. The OEIS name is printed as `abs((n) - gcd(a(n), 6n+5))`; the PARI program and the data use `abs(a(n) - gcd(a(n), 6n+5))`, which we follow. The definition reproduces the listed data, and the conjecture was checked
numerically for `n < 300000`.
-/

namespace OMA.S_oeis_a261306

/-- A261306(n) (offset 1): `a(1) = 1`, `a(n+1) = |a(n) - gcd(a(n), 6n+5)|`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => Int.natAbs ((a (n + 1) : ℤ) - (Nat.gcd (a (n + 1)) (6 * (n + 1) + 5) : ℤ))

theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → (6 * n + 5).Prime ∧ a (n + 1) = 6 * n + 5 := by
  sorry

end OMA.S_oeis_a261306
