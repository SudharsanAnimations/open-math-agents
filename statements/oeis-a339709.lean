import Mathlib

/-!
# OEIS A339709: least even number with exactly n decompositions as odd prime + semiprime

Source: https://oeis.org/A339709
Credit: Sudharsan Rajendiran

A339709(n) (offset 0) is the least even number having exactly `n` decompositions as the sum of an
odd prime and a semiprime, or `0` if there is no such number. J. M. Bergot and Robert Israel
(December 2020) conjecture that `a(12) = 0` but `a(n) > 0` for all other `n`; that is, no even
number has exactly `12` such decompositions, while for every `n ≠ 12` some even number has exactly
`n` of them. We state it in this existence form.

Conventions: a decomposition of `m` is an odd prime `p < m` with `m - p` a semiprime (a product of
two primes, not necessarily distinct: `Ω(m - p) = 2`, i.e. `(m - p).primeFactorsList.length = 2`);
`c m` is their number (A339708(k) = c(2k)). Even numbers are positive (`m = 2k` with `k ≥ 1`,
matching `a(0) = 2`).
-/

namespace OMA.S_oeis_a339709

/-- The number of decompositions of `m` as an odd prime plus a semiprime. -/
def c (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun p => p.Prime ∧ p ≠ 2 ∧ (m - p).primeFactorsList.length = 2).card

theorem main : (∀ k : ℕ, 1 ≤ k → c (2 * k) ≠ 12) ∧
    ∀ n : ℕ, n ≠ 12 → ∃ k : ℕ, 1 ≤ k ∧ c (2 * k) = n := by
  sorry

end OMA.S_oeis_a339709
