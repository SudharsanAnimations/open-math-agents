import Mathlib

/-!
# OEIS A073842: smallest unused root of n, otherwise smallest unused power of n

Source: https://oeis.org/A073842
Credit: Sudharsan Rajendiran

A073842 (offset 1): a(1) = 1; for n > 1, a(n) is the smallest positive integer root of n not
included earlier, if such a root exists, otherwise the smallest power of n not included earlier,
subject to a(n) <> n. The sequence is conjectured (in the OEIS entry) to be a rearrangement of the
natural numbers, i.e. a permutation of the positive integers; we state this conjecture.

Conventions: a root of `n` is an `m` with `m ^ k = n` for some `k ≥ 1`, and a power of `n` is
`n ^ k` with `k ≥ 1`; in both cases `m ≠ n` is required. `terms n` is the list `[a n, ..., a 1]`
(newest first) and `a n` is its head; `a 0 = 0` is a junk value outside the offset. For `n ≥ 2`
the set of unused powers is infinite, so the `sInf` in `next` is always attained.
-/

namespace OMA.S_oeis_a073842

/-- `m` is a root of `n` different from `n`, not occurring in `L`. -/
def IsNewRoot (n : ℕ) (L : List ℕ) (m : ℕ) : Prop :=
  m ∉ L ∧ m ≠ n ∧ ∃ k, 1 ≤ k ∧ m ^ k = n

/-- `m` is a power of `n` different from `n`, not occurring in `L`. -/
def IsNewPower (n : ℕ) (L : List ℕ) (m : ℕ) : Prop :=
  m ∉ L ∧ m ≠ n ∧ ∃ k, 1 ≤ k ∧ n ^ k = m

open Classical in
/-- The term following the earlier terms `L` at index `n`: the smallest new root of `n` if one
exists, otherwise the smallest new power of `n`. -/
noncomputable def next (n : ℕ) (L : List ℕ) : ℕ :=
  if ∃ m, IsNewRoot n L m then sInf {m | IsNewRoot n L m} else sInf {m | IsNewPower n L m}

/-- `terms n = [a n, ..., a 1]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | k + 2 => next (k + 2) (terms (k + 1)) :: terms (k + 1)

/-- A073842(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a073842
