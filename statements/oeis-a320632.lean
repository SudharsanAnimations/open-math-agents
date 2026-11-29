import Mathlib

/-!
# OEIS A320632: pairs of mutually non-dividing factorizations

Source: https://oeis.org/A320632
Credit: Sudharsan Rajendiran

A320632 lists the numbers `k` such that there exists a pair of factorizations of `k` into factors
`> 1` where no factor of one divides any factor of the other: 36, 60, 72, 84, ... Mats Granvik
conjectured that these are all the positive integers `k` such that
`sigma_0(k) - 2 > (bigomega(k) - 1) * omega(k)`, where `sigma_0 = A000005` (number of divisors),
`omega = A001221` (number of distinct prime factors) and `bigomega = A001222` (number of prime
factors with multiplicity). We state this characterization for all `k ≥ 2` (for `k = 1` neither side holds).

Conventions: a factorization of `k` into factors `> 1` is a multiset `f` of naturals `> 1` with
product `k`. The pair condition is `∀ x ∈ f, ∀ y ∈ g, ¬ x ∣ y ∧ ¬ y ∣ x` (this forces `f ≠ g`
unless both are empty, which happens only for `k = 1`; for `k = 1` both sides are false).
The inequality is taken in `ℤ`; `sigma_0 k = (Nat.divisors k).card`,
`omega k = k.primeFactors.card`, `bigomega k = (Nat.primeFactorsList k).length`.
-/

namespace OMA.S_oeis_a320632

/-- `f` is a factorization of `k` into factors greater than 1. -/
def IsFact (k : ℕ) (f : Multiset ℕ) : Prop := (∀ x ∈ f, 1 < x) ∧ f.prod = k

theorem main : ∀ k : ℕ, 2 ≤ k →
    ((∃ f g : Multiset ℕ, IsFact k f ∧ IsFact k g ∧ ∀ x ∈ f, ∀ y ∈ g, ¬ x ∣ y ∧ ¬ y ∣ x) ↔
      ((Nat.divisors k).card : ℤ) - 2 >
        (((Nat.primeFactorsList k).length : ℤ) - 1) * (k.primeFactors.card : ℤ)) := by
  sorry

end OMA.S_oeis_a320632
