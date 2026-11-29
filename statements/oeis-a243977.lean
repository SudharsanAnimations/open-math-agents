import Mathlib

/-!
# OEIS A243977: longest run of identical final digits of n^k

Source: https://oeis.org/A243977
Credit: Sudharsan Rajendiran

A243977(n) (offset 2) is the largest run of identical digits that `n^k` can end with for some `k`,
or 0 if there is no limit to such runs. Derek Orr (Jun 2014) conjectured that `a(53)`, `a(71)` and
`a(77)` are infinite, i.e. that for each of `n = 53, 71, 77` the powers `n^k` end in arbitrarily long
runs of identical digits (so that no finite maximum exists).

Conventions: `n^k` ends with a run of `L` identical digits `d` iff
`n^k % 10^L = d * ((10^L - 1) / 9)` (the number `dd...d` with `L` digits). For the three bases
considered `n^k` is never divisible by 10, so `d ≠ 0` automatically and `n^k ≥ 10^(L-1)`.
-/

namespace OMA.S_oeis_a243977

/-- Some power `n^k` ends with a run of `L` identical decimal digits. -/
def EndsWithRun (n L : ℕ) : Prop :=
  ∃ k d : ℕ, d < 10 ∧ n ^ k % 10 ^ L = d * ((10 ^ L - 1) / 9)

theorem main : ∀ L : ℕ, EndsWithRun 53 L ∧ EndsWithRun 71 L ∧ EndsWithRun 77 L := by
  sorry

end OMA.S_oeis_a243977
