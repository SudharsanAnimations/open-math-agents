import Mathlib

/-!
# OEIS A369615: prime powers whose neighbors have prime greatest odd divisor

Source: https://oeis.org/A369615
Credit: Sudharsan Rajendiran

A369615 lists the powers of primes `q` (A000961) such that the greatest odd divisor of `q - 1` and the
greatest odd divisor of `q + 1` are both prime. The known terms are
4, 11, 13, 23, 25, 27, 47, 81, 193, 383, 2187, 1594323. Jon E. Schoenfield (Jan 28 2024) conjectured
that `a(12) = 1594323` is the final term. We state that the set of such `q` is exactly the set of these
twelve numbers.

Conventions: a power of a prime is `IsPrimePow q` (so `q = p^k` with `k ≥ 1`; the term `1` of A000961
is excluded automatically, since the greatest odd divisor of `0` is taken to be `0`, not a prime).
The greatest odd divisor of `m` is `m / 2^(m.factorization 2)`.
-/

namespace OMA.S_oeis_a369615

/-- The greatest odd divisor of `m` (with value `0` at `m = 0`). -/
def oddPart (m : ℕ) : ℕ := m / 2 ^ (m.factorization 2)

/-- The defining property of A369615. -/
def P (q : ℕ) : Prop := IsPrimePow q ∧ (oddPart (q - 1)).Prime ∧ (oddPart (q + 1)).Prime

theorem main :
    {q : ℕ | P q} =
      ({4, 11, 13, 23, 25, 27, 47, 81, 193, 383, 2187, 1594323} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a369615
