import Mathlib

/-!
# OEIS A215174: least number with exactly one representation p^2 + q^2 having n prime divisors

Source: https://oeis.org/A215174
Credit: Sudharsan Rajendiran

A215174(n) (offset 1) is the least term of A214723 having `n` different prime divisors, or `0` if
no such term exists. A214723 lists the numbers of the form `p^2 + q^2`, with `p` and `q` prime, in
exactly one way. The entry conjectures: (1) for every `n`, `a(n) > 0`, i.e. some term of A214723
has exactly `n` distinct prime divisors; (2) for `n ≥ 3`, `a(n) ≡ 0 (mod 10)`. We state both, for
all `n ≥ 1`, as a conjunction.

Conventions: a representation of `m` is an unordered pair of primes, encoded as `(p, q)` with
`p ≤ q` and `p^2 + q^2 = m` (both lie in `[1, m]`); `m` is in A214723 iff it has exactly one such
representation. The number of different prime divisors is `m.primeFactors.card`. `a n` is defined
with `sInf` of the set of qualifying `m` (junk value `0` if the set is empty, matching the entry).
-/

namespace OMA.S_oeis_a215174

/-- The number of ways to write `m = p^2 + q^2` with primes `p ≤ q`. -/
def reps (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun pq => pq.1 ≤ pq.2 ∧ pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ^ 2 + pq.2 ^ 2 = m)).card

/-- The terms of A214723 with exactly `n` different prime divisors. -/
def S (n : ℕ) : Set ℕ :=
  {m | reps m = 1 ∧ m.primeFactors.card = n}

/-- A215174(n): the least term of A214723 with `n` different prime divisors (`0` if none). -/
noncomputable def a (n : ℕ) : ℕ := sInf (S n)

theorem main : ∀ n : ℕ, 1 ≤ n → (S n).Nonempty ∧ (3 ≤ n → a n % 10 = 0) := by
  sorry

end OMA.S_oeis_a215174
