import Mathlib

/-!
# OEIS A078754: thresholds beyond which [m, 2m] always holds more than n primes

Source: https://oeis.org/A078754
Credit: Sudharsan Rajendiran

A078754(n) (offset 1) is the number `k` such that for all `m > k` there are more than `n` primes
between `m` and `2m` (inclusive). The entry (Jason Earls, Jan 2003) says that the terms shown are only
conjectured values. We state that the 56 listed terms are correct.

Conventions: a(n) is read as the least such `k` (the only meaningful reading: every larger `k` also
works; the data agree, e.g. a(3) = 14 since [14, 28] contains exactly 3 primes 17, 19, 23). The
count of primes in `[m, 2m]` is `((Finset.Icc m (2 * m)).filter Nat.Prime).card`. The claim for
index `n` is `IsLeast {k | ∀ m > k, n < count m} (data n)`, for `1 ≤ n ≤ 56`. Checked numerically
(for m up to 2 * 10^5) to reproduce all listed terms.
-/

namespace OMA.S_oeis_a078754

/-- The number of primes `p` with `m ≤ p ≤ 2m`. -/
def primeCount (m : ℕ) : ℕ := ((Finset.Icc m (2 * m)).filter Nat.Prime).card

/-- The listed (conjectured) terms a(1), ..., a(56) of A078754. -/
def data : List ℕ :=
  [1, 8, 14, 20, 21, 26, 33, 35, 48, 50, 51, 63, 74, 75, 81, 86, 90, 111, 114, 116, 119, 120,
    128, 134, 140, 153, 155, 168, 174, 183, 186, 200, 204, 209, 215, 216, 219, 230, 243, 245,
    249, 284, 285, 288, 296, 299, 300, 303, 320, 321, 323, 326, 329, 338, 354, 363]

/-- The listed terms are correct: for each `1 ≤ n ≤ 56`, the `n`-th listed term is the least `k`
such that every `m > k` has more than `n` primes in `[m, 2m]`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 56 →
    IsLeast {k : ℕ | ∀ m : ℕ, k < m → n < primeCount m} (data.getD (n - 1) 0) := by
  sorry

end OMA.S_oeis_a078754
