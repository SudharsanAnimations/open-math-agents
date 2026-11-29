import Mathlib

/-!
# OEIS A316348: smallest k > 1 with gcd(k, m^k - m) = 1 for all m = 2..n

Source: https://oeis.org/A316348
Credit: Sudharsan Rajendiran

A316348(n) (offset 2) is the smallest `k > 1` such that `gcd(k, m^k - m) = 1` for all
`m = 2, ..., n`. The entry conjectures that all terms are in A121707, the numbers `k > 1` such
that `k^3` divides `Sum_{j=1..k-1} j^k`. We state: for every `n ≥ 2`, if `k` is the least element
of the set defining A316348(n), then `k^3` divides `Sum_{j=1..k-1} j^k`.

Conventions: `S n` is the set of `k > 1` with `Nat.gcd k (m^k - m) = 1` for all `m ∈ [2, n]`
(for `k ≥ 1`, `m^k ≥ m`, so the natural-number subtraction is exact); `IsLeast (S n) k` says that
`k = A316348(n)`, so the statement makes no separate existence claim.
-/

namespace OMA.S_oeis_a316348

/-- The set of `k > 1` with `gcd(k, m^k - m) = 1` for all `m = 2..n`. -/
def S (n : ℕ) : Set ℕ := {k : ℕ | 1 < k ∧ ∀ m ∈ Finset.Icc 2 n, Nat.gcd k (m ^ k - m) = 1}

theorem main :
    ∀ n k : ℕ, 2 ≤ n → IsLeast (S n) k → k ^ 3 ∣ ∑ j ∈ Finset.Ico 1 k, j ^ k := by
  sorry

end OMA.S_oeis_a316348
