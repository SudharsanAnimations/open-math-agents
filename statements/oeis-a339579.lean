import Mathlib

/-!
# OEIS A339579: least k such that n * 2^k - 1 is composite

Source: https://oeis.org/A339579
Credit: Sudharsan Rajendiran

A339579(n) (offset 1) is the least nonnegative integer `k` such that `n * 2^k - 1` is composite:
`4, 3, 5, 2, 0, 4, 0, 1, 0, 0, 0, 3, ...`. The entry (N. J. A. Sloane, Dec 2020; see Pomerance's
problem in R. K. Guy's problem list) states that the sequence is conjectured to grow without limit.
We state that it is unbounded: for every bound `B` there is `n ≥ 1` with `a(n) > B`.

Conventions: `m` is composite if `1 < m` and `m` is not prime (as in the PARI program, which
requires `t > 1`). `a n` is the `sInf` of the set of admissible `k` (were the set empty, `sInf`
would give `0`, which can only make the unboundedness claim harder, never easier). This reproduces
the first 60 terms of the data.
-/

namespace OMA.S_oeis_a339579

/-- A339579(n): the least `k` such that `n * 2^k - 1` is composite. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 < n * 2 ^ k - 1 ∧ ¬ (n * 2 ^ k - 1).Prime}

/-- Conjecture: A339579 is unbounded. -/
theorem main : ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < a n := by
  sorry

end OMA.S_oeis_a339579
