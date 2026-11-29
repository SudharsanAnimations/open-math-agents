import Mathlib

/-!
# OEIS A234359: Primes of the form 5^phi(k) + 5^(phi(n-k)/2) - 1

Source: https://oeis.org/A234359
Credit: Sudharsan Rajendiran

A234359(n) (offset 1) is the number of `k` with `2 < k < n - 2` such that
`5^phi(k) + 5^(phi(n-k)/2) - 1` is prime, where `phi` is Euler's totient function. Zhi-Wei Sun
(Dec 24 2013) conjectured that for any integer `a > 1` there is `N(a)` such that for `n > N(a)`,
`a^phi(k) + a^(phi(n-k)/2) - 1` is prime for some `2 < k < n - 2`, and that one may take
`N(5) = 5` (among other values). We state the instance for this sequence, `a = 5`: for every
`n > 5` there is `k` with `2 < k < n - 2` such that `5^phi(k) + 5^(phi(n-k)/2) - 1` is prime,
i.e. A234359(n) > 0 for all n > 5.

Conventions: `phi(n-k)/2` is natural-number division (`phi(m)` is even for `m > 2`, and `n - k > 2`
here). The expression is at least `5^2 + 5 - 1`, so natural-number subtraction is harmless. The
definition reproduces the listed data (checked numerically), and the claim holds for `5 < n < 200`.
-/

namespace OMA.S_oeis_a234359

/-- The candidate `5^phi(k) + 5^(phi(n-k)/2) - 1`. -/
def val (n k : ℕ) : ℕ := 5 ^ Nat.totient k + 5 ^ (Nat.totient (n - k) / 2) - 1

/-- A234359(n): the number of `k` with `2 < k < n - 2` such that `val n k` is prime. -/
def a (n : ℕ) : ℕ := ((Finset.Ioo 2 (n - 2)).filter fun k => (val n k).Prime).card

theorem main : ∀ n : ℕ, 5 < n → ∃ k : ℕ, 2 < k ∧ k < n - 2 ∧ (val n k).Prime := by
  sorry

end OMA.S_oeis_a234359
