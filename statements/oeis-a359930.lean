import Mathlib

/-!
# OEIS A359930: practical numbers between P(n) and P(n)^(1+1/n)

Source: https://oeis.org/A359930
Credit: Sudharsan Rajendiran

Let `P(n) = A005153(n)` be the `n`-th practical number (1, 2, 4, 6, 8, 12, ...). A359930(n) is the
number of practical numbers strictly between `P(n)` and `P(n)^(1+1/n)`. The entry is based on
Zhi-Wei Sun's conjecture that `P(n)^(1/n)` is strictly decreasing for `n ≥ 3` (the analogue of
Firoozbakht's conjecture), which implies `a(n) > 0` for `n ≥ 3`. We state both: for `n ≥ 3`,
`P(n+1)^(1/(n+1)) < P(n)^(1/n)`, and there is a practical number `m` with
`P(n) < m < P(n)^(1+1/n)`.

Conventions: `N` is practical when `N ≥ 1` and every `1 ≤ k ≤ N` is a sum of distinct divisors of
`N`; `P(n) = Nat.nth IsPractical (n - 1)` (`Nat.nth` is 0-indexed, offset 1). Real powers are
`Real.rpow`.
-/

namespace OMA.S_oeis_a359930

/-- `N` is a practical number (A005153). -/
def IsPractical (N : ℕ) : Prop :=
  0 < N ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → ∃ s ⊆ N.divisors, ∑ d ∈ s, d = k

/-- `P(n)`, the `n`-th practical number (`n ≥ 1`). -/
noncomputable def P (n : ℕ) : ℕ := Nat.nth IsPractical (n - 1)

theorem main :
    (∀ n : ℕ, 3 ≤ n →
      (P (n + 1) : ℝ) ^ ((1 : ℝ) / (n + 1)) < (P n : ℝ) ^ ((1 : ℝ) / n)) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ m : ℕ, IsPractical m ∧ (P n : ℝ) < m ∧
      (m : ℝ) < (P n : ℝ) ^ (1 + (1 : ℝ) / n)) := by
  sorry

end OMA.S_oeis_a359930
