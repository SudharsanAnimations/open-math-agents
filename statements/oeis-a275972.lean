import Mathlib

/-!
# OEIS A275972: Number of strict knapsack partitions of n

Source: https://oeis.org/A275972
Credit: Sudharsan Rajendiran

A strict knapsack partition of `n` is a set of positive integers summing to `n` such that every
subset has a different sum. A275972(n) is the number of strict knapsack partitions of `n`
(offset 0, with `a(0) = 1` counting the empty set). Gus Wiseman conjectured (Aug 2016) that
`a(n) < a(n+1)` if and only if `n` is even and positive.

Conventions: a strict partition of `n` is a finset `S` of elements of `[1, n]` with `∑ x ∈ S, x = n`;
it is knapsack when any two subsets `A, B ⊆ S` with equal sums are equal.
-/

namespace OMA.S_oeis_a275972

/-- Every two subsets of `S` with the same sum are equal. -/
abbrev IsKnapsack (S : Finset ℕ) : Prop :=
  ∀ A ∈ S.powerset, ∀ B ∈ S.powerset, ∑ x ∈ A, x = ∑ x ∈ B, x → A = B

/-- A275972(n): the number of sets of positive integers summing to `n` in which every subset has
a different sum. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x = n ∧ IsKnapsack S)).card

theorem main : ∀ n : ℕ, a n < a (n + 1) ↔ (Even n ∧ 0 < n) := by
  sorry

end OMA.S_oeis_a275972
