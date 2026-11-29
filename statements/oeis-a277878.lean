import Mathlib

/-!
# OEIS A277878: Rassias's conjecture

Source: https://oeis.org/A277878
Credit: Sudharsan Rajendiran

A277878(n) (offset 2) is the smallest prime `q` with `q > r` such that `p = (q + r + 1)/r`, where
`p = prime(n)` and `r = A277879(n)`. The entry notes that Rassias's conjecture is the claim that such
primes `q` and `r` exist for every `p = prime(n)`, `n ≥ 2` (that is, for every odd prime `p`), so
that A277878(n) is always defined.

Conventions: `prime n` is the `n`-th prime with `prime 1 = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`.
The condition `p = (q + r + 1)/r` (exact division) is stated as `q + r + 1 = p * r`.
-/

namespace OMA.S_oeis_a277878

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`, `prime 2 = 3`, ... -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- Rassias's conjecture as in A277878: for every `n ≥ 2` there are primes `r < q` with
`prime n = (q + r + 1)/r`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ q + r + 1 = prime n * r := by
  sorry

end OMA.S_oeis_a277878
