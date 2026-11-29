import Mathlib

/-!
# OEIS A301776: primes p such that every even n with 2 < n ≤ 2p is a sum of two primes ≤ p

Source: https://oeis.org/A301776
Credit: Sudharsan Rajendiran

A301776 lists the primes `p` with the property that all even numbers `n` with `2 < n ≤ 2p` are the
sum of two primes `≤ p`. The known terms are 2, 3, 5, 7, 13, 19, 109, and the entry conjectures that the
sequence is finite with these 7 terms only (verified there up to the first 10^5 primes).

We state the conjecture as the set equality: the set of such primes is exactly {2, 3, 5, 7, 13, 19, 109}.

Conventions: the two primes may be equal (e.g. 4 = 2 + 2).
-/

namespace OMA.S_oeis_a301776

/-- The defining property of A301776: every even `n` with `2 < n ≤ 2p` is `q + r` with `q, r` prime
and `q, r ≤ p`. -/
def Good (p : ℕ) : Prop :=
  ∀ n : ℕ, Even n → 2 < n → n ≤ 2 * p →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ p ∧ r ≤ p ∧ q + r = n

theorem main : {p : ℕ | p.Prime ∧ Good p} = (({2, 3, 5, 7, 13, 19, 109} : Finset ℕ) : Set ℕ) := by
  sorry

end OMA.S_oeis_a301776
