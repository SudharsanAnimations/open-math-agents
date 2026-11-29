import Mathlib

/-!
# OEIS A303541: Numbers of the form k^2 + binomial(2m, m)

Source: https://oeis.org/A303541
Credit: Sudharsan Rajendiran

A303541 lists the numbers of the form `k^2 + binomial(2m, m)` with `k` and `m` nonnegative
integers. Zhi-Wei Sun (Apr 2018) notes that the conjecture in A303540 has the following equivalent
version: each integer `n > 1` can be written as the sum of two terms of this sequence (verified for
`n = 2..10^10`). We state this version.

Conventions: the two terms may be equal; `S` is the set of numbers `k^2 + Nat.choose (2m) m`.
-/

namespace OMA.S_oeis_a303541

/-- The terms of A303541. -/
def S : Set ℕ := {s | ∃ k m : ℕ, s = k ^ 2 + Nat.choose (2 * m) m}

theorem main : ∀ n : ℕ, 1 < n → ∃ s ∈ S, ∃ t ∈ S, n = s + t := by
  sorry

end OMA.S_oeis_a303541
