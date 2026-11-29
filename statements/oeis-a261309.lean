import Mathlib

/-!
# OEIS A261309: u(n+1) = |u(n) - gcd(u(n), 9n+8)|, u(1) = 1

Source: https://oeis.org/A261309
Credit: Sudharsan Rajendiran

A261309 (offset 1, M. F. Hasler, Aug 2015): `u(1) = 1` and `u(n+1) = |u(n) - gcd(u(n), 9n+8)|`
(data: 1, 0, 26, 25, ..., 1, 0, 269, ...). The entry states: it is conjectured that for all
`n > 2`, `u(n) = 0` implies that `u(n+1) = 9n+8` is prime (cf. A186261).

Conventions: `u 0 = 0` is a placeholder outside the offset; the absolute value is taken in `ℤ`.
Since `gcd(0, m) = m`, `u(n) = 0` forces `u(n+1) = 9n+8`; the conjecture is stated as: for every
`n > 2` with `u n = 0`, `u (n+1) = 9n+8` and `9n+8` is prime.
-/

namespace OMA.S_oeis_a261309

/-- A261309: `u 1 = 1`, `u (n+1) = |u n - gcd(u n, 9n+8)|` for `n ≥ 1`. -/
def u : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => Int.natAbs ((u (n + 1) : ℤ) - Nat.gcd (u (n + 1)) (9 * (n + 1) + 8))

theorem main : ∀ n : ℕ, 2 < n → u n = 0 → u (n + 1) = 9 * n + 8 ∧ (9 * n + 8).Prime := by
  sorry

end OMA.S_oeis_a261309
