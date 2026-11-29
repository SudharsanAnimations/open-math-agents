import Mathlib

/-!
# OEIS A195465: the first a(n) n-gap primes are lessers of twin primes, a(n) maximal

Source: https://oeis.org/A195465
Credit: Sudharsan Rajendiran

A prime `p` with next prime `q` is an `n`-gap prime if there is no prime strictly between `n * p`
and `n * q` (cf. A195270 for `n = 3`). A195465(n) is the number of initial `n`-gap primes (in
increasing order) that are lessers of twin primes. Vladimir Shevelev conjectured (Sep 2011) that
`a(n) > 0` for `n > 1`, which the entry notes is equivalent to: every term of A195325 (the least
`n`-gap prime, `n >= 2`) is a lesser of twin primes. We state this equivalent form: for every
`n >= 2`, if `p` is the least `n`-gap prime, then `p + 2` is prime.

Conventions: `nextPrime p` is the least prime `> p`. `IsLeast` is used so that no existence claim
is added beyond the conjecture (`a(n) > 0` says exactly that the first `n`-gap prime is a lesser
twin prime).
-/

namespace OMA.S_oeis_a195465

/-- The least prime strictly greater than `p`. -/
def nextPrime (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p + 1))

/-- `p` is an `n`-gap prime: `p` is prime and no prime lies strictly between `n * p` and
`n * nextPrime p`. -/
def IsGapPrime (n p : ℕ) : Prop :=
  p.Prime ∧ ∀ r : ℕ, r.Prime → n * p < r → n * nextPrime p ≤ r

/-- Conjecture: for `n >= 2`, the least `n`-gap prime (A195325(n)) is a lesser of twin primes,
equivalently A195465(n) > 0. -/
theorem main : ∀ n p : ℕ, 2 ≤ n → IsLeast {p | IsGapPrime n p} p → (p + 2).Prime := by
  sorry

end OMA.S_oeis_a195465
