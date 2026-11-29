import Mathlib

/-!
# OEIS A386424: numbers k such that sigma(k) has the same powerful part as k

Source: https://oeis.org/A386424
Credit: Sudharsan Rajendiran

A386424 lists the numbers `k` such that `sigma(k)` has the same powerful part as `k`, where
`sigma` is the sum of divisors function and the powerful part (A057521) of
`n = Product p_i^(e_i)` is `Product_{e_i > 1} p_i^(e_i)`: 1, 2, 5, 12, 13, ... Antti Karttunen
stated three conjectures (Sep 12 2025):
1. the initial 1 is the only square in this sequence, and `a(2) = 2` is the only term that is
   twice a square;
2. A323653 (multiperfect numbers `m` such that `sigma(m)` is also multiperfect) is a subsequence;
3. the only common term with A387727 (numbers `k` such that the powerful part of `sigma(k)` is
   `≥ k`) is 1.
We state all three, as a conjunction.

Conventions: `sigma k = ∑ d ∈ Nat.divisors k, d`; `pp n` is the powerful part, computed from
`Nat.factorization`. A multiperfect number is an `m > 0` with `m ∣ sigma m`.
-/

namespace OMA.S_oeis_a386424

/-- The sum of divisors. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d

/-- The powerful part of `n` (A057521). -/
def pp (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, if 2 ≤ n.factorization p then p ^ n.factorization p else 1

/-- `k` is a term of A386424. -/
def InSeq (k : ℕ) : Prop := 1 ≤ k ∧ pp (sigma k) = pp k

/-- `m` is multiperfect. -/
def Multiperfect (m : ℕ) : Prop := 0 < m ∧ m ∣ sigma m

theorem main :
    ((∀ k : ℕ, InSeq k → IsSquare k → k = 1) ∧
      (∀ k : ℕ, InSeq k → (∃ m : ℕ, k = 2 * m ^ 2) → k = 2)) ∧
    (∀ m : ℕ, Multiperfect m → Multiperfect (sigma m) → InSeq m) ∧
    (∀ k : ℕ, InSeq k → k ≤ pp (sigma k) → k = 1) := by
  sorry

end OMA.S_oeis_a386424
