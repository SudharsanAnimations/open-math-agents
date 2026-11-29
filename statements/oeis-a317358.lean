import Mathlib

/-!
# OEIS A317358: least k > 1 with 1^(k-1) + ... + n^(k-1) = n (mod k)

Source: https://oeis.org/A317358
Credit: Sudharsan Rajendiran

A317358(n), for `n ≥ 1`, is the smallest number `k > 1` such that
`1^(k-1) + 2^(k-1) + ... + n^(k-1) ≡ n (mod k)`. Such a `k` always exists (any prime `k > n`
works by Fermat's little theorem), so the infimum below is attained.

The entry (Thomas Ordowski, 2018) conjectures that all composite terms of the sequence belong to
A121707, the numbers `m > 1` such that `m^3` divides `Sum_{k=1..m-1} k^m`.

Conventions: terms are always `> 1`, so a composite term is a term that is not prime. We state the
conjecture for every index `n ≥ 1`. A121707 membership is defined inline.
-/

namespace OMA.S_oeis_a317358

/-- A317358(n): the least `k > 1` with `Sum_{j=1..n} j^(k-1) ≡ n (mod k)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 < k ∧ (∑ j ∈ Finset.Icc 1 n, j ^ (k - 1)) ≡ n [MOD k]}

/-- Membership in A121707: `m > 1` and `m^3` divides `Sum_{k=1..m-1} k^m`. -/
def InA121707 (m : ℕ) : Prop :=
  1 < m ∧ m ^ 3 ∣ ∑ k ∈ Finset.Ico 1 m, k ^ m

theorem main : ∀ n : ℕ, 1 ≤ n → ¬ (a n).Prime → InA121707 (a n) := by
  sorry

end OMA.S_oeis_a317358
