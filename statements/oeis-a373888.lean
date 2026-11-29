import Mathlib

/-!
# OEIS A373888: length of the longest arithmetic progression of primes ending with prime(n)

Source: https://oeis.org/A373888
Credit: Sudharsan Rajendiran

A373888(n) is the greatest `k` such that there exists `d > 0` with `prime(n) - j*d` prime for
`j = 0, ..., k-1`. The entry conjectures that `a(n) >= 3` for `n >= 13` and that
`a(n) -> oo` as `n -> oo`. We state both, the limit as: for every `M` there is `N` with `a(n) >= M`
for all `n >= N`.

Conventions: offset 1, `prime(m) = Nat.nth Nat.Prime (m - 1)`. Subtraction is in `ℕ`; a truncated
value `0` is not prime, so it never counts. The defining set is bounded (any valid `k` satisfies
`k <= prime(n)`) and contains `1`, so `sSup` is its maximum.
-/

namespace OMA.S_oeis_a373888

/-- The m-th prime, offset 1. -/
noncomputable def prime (m : ℕ) : ℕ := Nat.nth Nat.Prime (m - 1)

/-- A373888(n): the greatest `k` such that `prime(n) - j*d` is prime for all `j < k`, for some `d > 0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ d : ℕ, 0 < d ∧ ∀ j < k, (prime n - j * d).Prime}

theorem main :
    (∀ n : ℕ, 13 ≤ n → 3 ≤ a n) ∧ (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ a n) := by
  sorry

end OMA.S_oeis_a373888
