import Mathlib

/-!
# OEIS A331625: numbers k such that both k and k+1 are exceptional

Source: https://oeis.org/A331625
Credit: Sudharsan Rajendiran

A number m is exceptional (A072066) if A005179(m) < A037019(m), where A005179(m) is the least
positive integer with exactly m divisors and A037019(m) = 2^(p_1 - 1) 3^(p_2 - 1) ...
prime(k)^(p_k - 1) for the prime factorization m = p_1 p_2 ... p_k with p_1 >= p_2 >= ... >= p_k.
A331625 lists the k with k and k+1 both exceptional.

The entry conjectures: for every p > 0 there exist infinitely many k such that k, k+1, ...,
k+p-1 are all exceptional (in particular infinitely many k with k and k+1 exceptional).
We state the general claim for every p >= 1.

Conventions: the prime factors with multiplicity are Nat.primeFactorsList m reversed (descending);
prime(i+1) = Nat.nth Nat.Prime i.
-/

namespace OMA.S_oeis_a331625

/-- A005179(n): the least positive integer with exactly n divisors. -/
noncomputable def A005179 (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m.divisors.card = n}

/-- A037019(n): with the prime factors p_1 >= p_2 >= ... of n (with multiplicity),
the product of prime(i)^(p_i - 1). -/
noncomputable def A037019 (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n.primeFactorsList.length,
    Nat.nth Nat.Prime i ^ (n.primeFactorsList.reverse.getD i 0 - 1)

/-- m is exceptional (A072066). -/
def Exceptional (m : ℕ) : Prop :=
  A005179 m < A037019 m

theorem main : ∀ p : ℕ, 0 < p → Set.Infinite {k : ℕ | ∀ i < p, Exceptional (k + i)} := by
  sorry

end OMA.S_oeis_a331625
