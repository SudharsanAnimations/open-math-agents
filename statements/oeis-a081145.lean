import Mathlib

/-!
# OEIS A081145: the Slater-Velez permutation and its differences

Source: https://oeis.org/A081145
Credit: Sudharsan Rajendiran

A081145 (offset 1): `a(1) = 1`; thereafter `a(n)` is the least positive integer which has not
already occurred and is such that `|a(n) - a(n-1)|` is different from any `|a(k) - a(k-1)|` which
has already occurred. Slater and Velez (1977) proved that this sequence is a permutation of the
positive integers and conjectured that its absolute difference sequence (A308007,
`|a(n+1) - a(n)|` for `n ≥ 1`) is also a permutation of the positive integers. We state this
conjecture.

Conventions: `terms k = [a (k+1), ..., a 1]` (newest first), `terms 0 = [1]`; `diffs l` lists the
absolute differences of consecutive entries of `l`. `a n = (terms (n - 1)).headD 0` for `n ≥ 1`,
and `d n = |a (n+1) - a n|`.
-/

namespace OMA.S_oeis_a081145

/-- Absolute differences of consecutive entries of a list. -/
def diffs (l : List ℕ) : List ℕ := (l.zip l.tail).map fun q => Int.natAbs ((q.1 : ℤ) - q.2)

/-- The next term after the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ Int.natAbs ((m : ℤ) - l.headD 0) ∉ diffs l}

/-- `terms k = [a (k+1), ..., a 1]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A081145(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- A308007(n) = |a(n+1) - a(n)|. -/
noncomputable def d (n : ℕ) : ℕ := Int.natAbs ((a (n + 1) : ℤ) - a n)

theorem main : Set.BijOn d {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a081145
