import Mathlib

/-!
# OEIS A280659: consecutive sums with at least 5 distinct prime factors

Source: https://oeis.org/A280659
Credit: Sudharsan Rajendiran

A280659 is the lexicographically earliest sequence of distinct positive terms such that the sum of
two consecutive terms has at least 5 distinct prime factors. Rémy Sigrist (April 2017) conjectures
that this sequence is a permutation of the natural numbers and that `a(n) ~ n`. We state both.

Conventions: the offset is 1 and `a(1) = 1`; the number of distinct prime factors is
`Finset.card` of `Nat.primeFactors`. The sequence is built greedily: `terms k = [a(k+1), ..., a(1)]`
(newest first) and the next term is the least unused positive integer `v` with
`omega (a(k+1) + v) ≥ 5` (`sInf`; such `v` always exist, since the set of admissible `v` is infinite; this greedy choice
reproduces the first 3000 b-file terms). The permutation
claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}` and `a(n) ~ n` is
`Tendsto (fun n => a n / n) atTop (nhds 1)` over `ℝ`.
-/

namespace OMA.S_oeis_a280659

/-- The next term after the list `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {v | 0 < v ∧ v ∉ l ∧ 5 ≤ (l.headD 0 + v).primeFactors.card}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A280659(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

open Filter Topology in
theorem main :
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a280659
