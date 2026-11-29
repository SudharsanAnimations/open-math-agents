import Mathlib

/-!
# OEIS A074483: eventually constant differences of b(k+1,n) = b(k,n) + (b(k,n) mod (k+n))

Source: https://oeis.org/A074483
Credit: Sudharsan Rajendiran

Consider the recursion `b(1,n) = 1`, `b(k+1,n) = b(k,n) + (b(k,n) mod (k+n))`; then there is a
number `x` such that `b(k,n) - b(k-1,n)` is a constant `x` depending only on `n`, for `k > y`.
A074482(n) (offset 0) is `x` and A074483(n) is `y`; A074483 gives the threshold `y` (the least such `y`). The entries
conjecture that `a(n)` is defined for all `n` (for both A074482 and A074483), i.e. that for every
`n ≥ 0` the differences `b(k,n) - b(k-1,n)` are eventually constant. We state this conjecture.

Conventions: `b n k` is `b(k,n)` for `k ≥ 1` (`b n 0 = 1` is an unused placeholder; we require
the threshold `y ≥ 1` so that it never enters). The sequence is nondecreasing in `k`, so the
natural subtraction is exact.
-/

namespace OMA.S_oeis_a074483

/-- `b n k = b(k,n)`: `b(1,n) = 1`, `b(k+1,n) = b(k,n) + (b(k,n) mod (k+n))`. -/
def b (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => b n (k + 1) + b n (k + 1) % (k + 1 + n)

theorem main : ∀ n : ℕ, ∃ x y : ℕ, 1 ≤ y ∧ ∀ k : ℕ, y < k → b n k - b n (k - 1) = x := by
  sorry

end OMA.S_oeis_a074483
