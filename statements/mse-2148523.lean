import Mathlib

/-!
# Factorials equal to a product of at least two consecutive numbers larger than the number

Source: https://math.stackexchange.com/questions/2148523
Credit: Sudharsan Rajendiran

The question asks for all numbers `n` such that `n!` equals the product of more than one
consecutive numbers, all greater than `n`. Writing the factors as `m + 1, ..., m + k` with
`m ≥ n` and `k ≥ 2`, this is the nontrivial case of the equation `n! · m! = (m + k)!`, whose only
known solution is `6! · 7! = 10!`, giving `6! = 8 · 9 · 10`. The question is open in the thread.
We state the expected answer: `n = 6` is the only such number.

Conventions: `n, m, k` are natural numbers; the product is `∏ i ∈ Finset.Icc (m + 1) (m + k), i`,
so every factor is greater than `n` exactly when `n ≤ m`.
-/

namespace OMA.S_mse_2148523

/-- `n!` is a product of at least two consecutive numbers, all greater than `n`. -/
def IsGood (n : ℕ) : Prop :=
  ∃ m k : ℕ, n ≤ m ∧ 2 ≤ k ∧ n.factorial = ∏ i ∈ Finset.Icc (m + 1) (m + k), i

theorem main : {n : ℕ | IsGood n} = {6} := by
  sorry

end OMA.S_mse_2148523
