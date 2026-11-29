import Mathlib

/-!
# OEIS A358132: sums of two primes p + q = k with p*q ± k and p*q ± sopfr(k) all prime

Source: https://oeis.org/A358132
Credit: Sudharsan Rajendiran

A358132 lists the numbers `k` for which there is a pair of primes `(p, q)` with `p + q = k` such
that `p*q + k`, `p*q - k`, `p*q + A001414(k)` and `p*q - A001414(k)` are all prime, where A001414(k)
is the sum of the prime factors of `k` with multiplicity. The entry conjectures that the sequence
includes all sufficiently large `k` such that both `k` and `A001414(k)` are divisible by 6.

Conventions: subtraction is in `ℕ`; it does not truncate here since `p*q ≥ p + q = k ≥ A001414(k)`
for primes `p, q`.
-/

namespace OMA.S_oeis_a358132

/-- A001414(k): the sum of the prime factors of `k` counted with multiplicity. -/
def sopfr (k : ℕ) : ℕ := k.factorization.sum fun p e => p * e

/-- Membership in A358132. -/
def InSeq (k : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k ∧ (p * q + k).Prime ∧ (p * q - k).Prime ∧
    (p * q + sopfr k).Prime ∧ (p * q - sopfr k).Prime

/-- Conjecture: every sufficiently large `k` with `6 ∣ k` and `6 ∣ sopfr k` is in A358132. -/
theorem main : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 6 ∣ k → 6 ∣ sopfr k → InSeq k := by
  sorry

end OMA.S_oeis_a358132
