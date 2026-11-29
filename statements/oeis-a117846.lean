import Mathlib

/-!
# OEIS A117846: eventual difference of b(k+1) = b(k) + (b(k) mod k), b(1) = 2n - 1

Source: https://oeis.org/A117846
Credit: Sudharsan Rajendiran

Given `n`, let `b(k)` be defined by `b(k+1) = b(k) + (b(k) mod k)`, `b(1) = 2n - 1`, where
`b(k) mod k` is the least nonnegative residue. A117846(n) (offset 1) is the common value of
`b(k+1) - b(k)` for all large `k` if such exists, and 0 otherwise (97, 1, 2, 2, 316, ...). The entry
states the plausible conjecture that `a(n)` is never zero, that is, all the sequences `b(k)` are
arithmetic progressions from some point on. We state this for every `n ≥ 1`.

Conventions: `b n k` is `b(k)` for `k ≥ 1` (`b n 0 = 0` is an unused placeholder; the threshold
`y ≥ 1` keeps it out). `b` is nondecreasing in `k`, so the natural subtraction is exact. (A common
value is automatically positive, since `b(k) mod k = 0` for all large `k` is impossible.)
-/

namespace OMA.S_oeis_a117846

/-- `b n k = b(k)` with `b(1) = 2n - 1` and `b(k+1) = b(k) + (b(k) mod k)`. -/
def b (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2 * n - 1
  | k + 2 => b n (k + 1) + b n (k + 1) % (k + 1)

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ x y : ℕ, 1 ≤ y ∧ ∀ k : ℕ, y ≤ k → b n (k + 1) - b n k = x := by
  sorry

end OMA.S_oeis_a117846
