import Mathlib

/-!
# OEIS A360380: the diagonal of the Wythoff array that includes prime(n)

Source: https://oeis.org/A360380
Credit: Sudharsan Rajendiran

A360380(n) is the number of the diagonal of the Wythoff array (A035513) that includes `prime(n)`,
with diagonals indexed as in A191360. Clark Kimberling conjectured (Feb 2023) that every integer
occurs infinitely many times in this sequence, i.e., every diagonal includes infinitely many primes.
We state the second (equivalent) form: for every integer `d`, the diagonal `d` contains infinitely
many primes.

Conventions: the Wythoff array is `W(i, j) = F(j+1) * floor(i * phi) + (i - 1) * F(j)` for
`i, j ≥ 1`, with `F = Nat.fib` (`F(1) = F(2) = 1`) and `phi` the golden ratio (this is the formula of
the OEIS programs). Following A191360, the diagonal containing `W(i, j)` has number `j - i`, so
diagonal `d` is `{W(i, j) : i, j ≥ 1, j - i = d}`.
-/

namespace OMA.S_oeis_a360380

/-- The Wythoff array `W(i, j) = F(j+1) * floor(i * phi) + (i - 1) * F(j)` (used for `i, j ≥ 1`). -/
noncomputable def W (i j : ℕ) : ℕ :=
  Nat.fib (j + 1) * ⌊(i : ℝ) * Real.goldenRatio⌋₊ + (i - 1) * Nat.fib j

/-- The primes in diagonal number `d` of the Wythoff array. -/
def diagPrimes (d : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ (j : ℤ) - i = d ∧ W i j = p}

theorem main : ∀ d : ℤ, (diagPrimes d).Infinite := by
  sorry

end OMA.S_oeis_a360380
