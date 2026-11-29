import Mathlib

/-!
# OEIS A257315: EKG-type sequence on the numbers of the form prime + 32

Source: https://oeis.org/A257315
Credit: Sudharsan Rajendiran

A257315: `a(1) = 34`, `a(2) = 35`; for `n > 2`, `a(n)` is the smallest number of the form
prime + 32 not already used which shares a factor with `a(n-1)` (offset 1; data 34, 35, 45, 39,
51, 63, 49, 91, 105, 55, ...). The entry conjectures that `a(n) - 32` is a permutation of the primes.

Conventions: shares a factor means `1 < Nat.gcd m a(n-1)`. `terms k` is `[a(1), ..., a(k+2)]` in
index order and `next L` is the least admissible `m` after the list `L` of earlier terms. Since
every term is at least 34, `a(n) - 32` (truncated subtraction) is the exact difference. The
definitions reproduce the listed data (checked numerically).
-/

namespace OMA.S_oeis_a257315

/-- The next term after the list `L = [a(1), ..., a(n-1)]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 32 ≤ m ∧ (m - 32).Prime ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getLastD 0)}

/-- `terms k = [a(1), ..., a(k+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [34, 35]
  | k + 1 => terms k ++ [next (terms k)]

/-- A257315(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn (fun n => a n - 32) {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime} := by
  sorry

end OMA.S_oeis_a257315
