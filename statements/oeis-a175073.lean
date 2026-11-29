import Mathlib

/-!
# OEIS A175073: primes whose iteration r -> r mod (largest prime < r) ends at 1

Source: https://oeis.org/A175073
Credit: Sudharsan Rajendiran

A175073 lists the primes `q` with result 1 under iterations of `r -> r mod p`, `p` the largest
prime `< r`, starting at `r = q` (data 3, 11, 17, 23, 29, 37, 41, ...). Harvey P. Dale (Jan 2014)
conjectures that under this iteration procedure all primes eventually yield either a 2 or a 1
(verified for the first 2 million primes).

Conventions: `prevPrime r` is the largest prime `< r` (`Nat.findGreatest`, which is 0 when there is
none, i.e. for `r ≤ 2`); `f r = r % prevPrime r`. The conjecture: from every prime `q`, some iterate
of `f` equals 1 or 2 (for `q = 2` this holds at the start).
-/

namespace OMA.S_oeis_a175073

/-- The largest prime strictly below `r` (0 if there is none). -/
def prevPrime (r : ℕ) : ℕ := Nat.findGreatest Nat.Prime (r - 1)

/-- One iteration step `r -> r mod (largest prime < r)`. -/
def f (r : ℕ) : ℕ := r % prevPrime r

theorem main : ∀ q : ℕ, q.Prime → ∃ i : ℕ, f^[i] q = 1 ∨ f^[i] q = 2 := by
  sorry

end OMA.S_oeis_a175073
