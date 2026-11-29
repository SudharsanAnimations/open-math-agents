import Mathlib

/-!
# OEIS A066818: least k such that n plus the sum of the first k Sophie Germain primes is prime

Source: https://oeis.org/A066818
Credit: Sudharsan Rajendiran

A066818(n) is the least `k` such that `n + Sum_{i=1..k} A005384(i)` is prime, or 0 if none exists,
where A005384 are the Sophie Germain primes 2, 3, 5, 11, 23, ... The entry suggests (empirically)
that `a(n)` is nonzero for every `n`, i.e. every `n` is the difference between a prime and a
partial sum of the Sophie Germain primes. We state: for every `n ≥ 1` there is `k ≥ 1` with
`n + Sum_{i=1..k} A005384(i)` prime.

Conventions: the offset is 1; `k` ranges over positive integers (as in the data, e.g. `a(2) = 2`
although 2 itself is prime). A005384(i) for `i ≥ 1` is `Nat.nth` of the Sophie Germain primes at
index `i - 1`.
-/

namespace OMA.S_oeis_a066818

/-- `p` is a Sophie Germain prime: `p` and `2p + 1` are both prime. -/
def IsSG (p : ℕ) : Prop := p.Prime ∧ (2 * p + 1).Prime

/-- The sum of the first `k` Sophie Germain primes. -/
noncomputable def sgSum (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, Nat.nth IsSG i

/-- Conjecture: A066818(n) is nonzero for every `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (n + sgSum k).Prime := by
  sorry

end OMA.S_oeis_a066818
