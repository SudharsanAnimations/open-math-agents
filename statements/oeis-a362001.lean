import Mathlib

/-!
# OEIS A362001: numbers k such that the digits of k^2 are a subsequence of the digits of 2^k

Source: https://oeis.org/A362001
Credit: Sudharsan Rajendiran

A362001 lists the numbers `k` such that the decimal digits of `k^2` form a subsequence (not
necessarily contiguous, order preserved) of the decimal digits of `2^k`. The entry asks whether the
sequence contains all numbers `> 327` (`327` itself is not a term); Michael S. Branicky (Apr 03 2023)
reports this conjecture is true up to `10^6`. We state: every `k > 327` is a term.

Conventions: digits are `Nat.digits 10` (least significant first); being a subsequence is
`List.Sublist`, which is invariant under reversing both lists, so the digit order convention does
not matter.
-/

namespace OMA.S_oeis_a362001

/-- `k` is in A362001: the decimal digits of `k^2` are a subsequence of those of `2^k`. -/
def IsTerm (k : ℕ) : Prop := List.Sublist (Nat.digits 10 (k ^ 2)) (Nat.digits 10 (2 ^ k))

theorem main : ∀ k : ℕ, 327 < k → IsTerm k := by
  sorry

end OMA.S_oeis_a362001
