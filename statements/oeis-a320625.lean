import Mathlib

/-!
# OEIS A320625: a(n) = A006134((3^n-1)/2)/3^n

Source: https://oeis.org/A320625
Credit: Sudharsan Rajendiran

A006134(m) is `Sum_{k=0..m} binomial(2k, k)`, and A320625(n) is `A006134((3^n-1)/2)/3^n`, which the
OEIS entry notes is always an integer. The entry conjectures that for `n > 0`,
`a(n) ≡ 1 (mod 3)` for odd `n` and `a(n) ≡ 2 (mod 3)` for even `n`.

Conventions: the quotient is taken with natural-number division, which is exact here since
`3^n` divides `A006134((3^n-1)/2)` (as noted in the OEIS entry); `(3^n-1)/2` is also an exact
natural-number division since `3^n` is odd.
-/

namespace OMA.S_oeis_a320625

/-- A006134(m) = `Sum_{k=0..m} binomial(2k, k)`. -/
def centralSum (m : ℕ) : ℕ := ∑ k ∈ Finset.range (m + 1), (2 * k).choose k

/-- A320625(n) = `A006134((3^n-1)/2)/3^n`. -/
def a (n : ℕ) : ℕ := centralSum ((3 ^ n - 1) / 2) / 3 ^ n

theorem main :
    ∀ n : ℕ, 0 < n → (Odd n → a n % 3 = 1) ∧ (Even n → a n % 3 = 2) := by
  sorry

end OMA.S_oeis_a320625
