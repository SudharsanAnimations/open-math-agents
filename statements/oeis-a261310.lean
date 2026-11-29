import Mathlib

/-!
# OEIS A261310: a(n+1) = |a(n) - gcd(a(n), 10n+9)|, a(1) = 1

Source: https://oeis.org/A261310
Credit: Sudharsan Rajendiran

A261310: `a(1) = 1`, `a(n+1) = |a(n) - gcd(a(n), 10n + 9)|`. When `a(n) = 0` we get
`a(n+1) = gcd(0, 10n+9) = 10n + 9`. The OEIS entry conjectures that for all `n`, `a(n) = 0` implies
that `a(n+1) = 10n + 9` is prime (cf. A186263). We state: for all `n ≥ 1`, if `a(n) = 0` then
`a(n+1) = 10n + 9` and `10n + 9` is prime.

Conventions: `c k = a(k+1)`, `c 0 = 1`, `c (k+1) = |c k - gcd(c k, 10(k+1) + 9)|` with the
absolute value taken in `ℤ` (`Int.natAbs`); `a n = c (n - 1)` for `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a261310

/-- `c k = A261310(k+1)`. -/
def c : ℕ → ℕ
  | 0 => 1
  | k + 1 => ((c k : ℤ) - (Nat.gcd (c k) (10 * (k + 1) + 9) : ℤ)).natAbs

/-- A261310(n) for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := c (n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → a (n + 1) = 10 * n + 9 ∧ (10 * n + 9).Prime := by
  sorry

end OMA.S_oeis_a261310
