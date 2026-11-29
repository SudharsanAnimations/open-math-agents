import Mathlib

/-!
# OEIS A290844: the array A(n, k) = (Sum_{i=1..n} i^k) - (n+1)^k

Source: https://oeis.org/A290844
Credit: Sudharsan Rajendiran

A290844 is the square array A(n, k) = (Sum_{i=1..n} i^k) - (n+1)^k for n >= 1, k >= 1, read by
antidiagonals downwards. Paul Erdős conjectured that A(n, k) = 0 only for (n, k) = (2, 1)
(the Erdős–Moser equation 1^k + 2^k + ... + n^k = (n+1)^k).

Conventions: A(n, k) is an integer, defined for all `n k : ℕ`; the conjecture is stated for
`n ≥ 1`, `k ≥ 1` as in the definition of the array. The antidiagonal reading order is irrelevant
to the statement.
-/

namespace OMA.S_oeis_a290844

/-- A290844 array entry: A(n, k) = (Sum_{i=1..n} i^k) - (n+1)^k. -/
def A (n k : ℕ) : ℤ := (∑ i ∈ Finset.Icc 1 n, (i : ℤ) ^ k) - ((n : ℤ) + 1) ^ k

/-- Erdős's conjecture: for n, k ≥ 1, A(n, k) = 0 exactly when (n, k) = (2, 1). -/
theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → (A n k = 0 ↔ n = 2 ∧ k = 1) := by
  sorry

end OMA.S_oeis_a290844
