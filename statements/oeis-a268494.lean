import Mathlib

/-!
# OEIS A268494: indices of late birds in A268630

Source: https://oeis.org/A268494
Credit: Sudharsan Rajendiran

A268630 is the lexicographically earliest sequence `b` of distinct nonnegative integers with
`b(0) = 0` and `b(n)^2 + b(n+1)` prime for all `n`; it is conjectured to be a permutation of the
nonnegative integers. A268494 lists the indices `n` of the late birds of `b`, i.e. those `n` with
`b(n) < b(k)` for all `k > n`.

The entry states: assuming A268630 is a permutation of the nonnegative integers, the
characterization in the name is equivalent to saying that `b(n)` is the least number not occurring
earlier in `b`; and the sequence defined that way (the indices `n` where `b(n)` is the least number not
among `b(0), ..., b(n-1)`) is finite if and only if A268630 is not a permutation of the nonnegative
integers. We state both claims as a conjunction.

Conventions: `b` is built greedily (which gives the lexicographically earliest such sequence, since a
suitable next term always exists): `tab n` is the list `[b 0, ..., b n]`, and the next term is the least
`k` not in `tab n` with `(b n)^2 + k` prime. Permutation of the nonnegative integers is
`Function.Bijective b`.
-/

namespace OMA.S_oeis_a268494

/-- `tab n = [b 0, ..., b n]` for the greedy sequence A268630. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    tab n ++ [sInf {k : ℕ | k ∉ tab n ∧ Nat.Prime (((tab n).getLast?.getD 0) ^ 2 + k)}]

/-- A268630(n). -/
noncomputable def b (n : ℕ) : ℕ := (tab n).getD n 0

/-- `n` is a late bird of A268630: `b n < b k` for every `k > n`. -/
def LateBird (n : ℕ) : Prop := ∀ k, n < k → b n < b k

/-- `b n` is the least number not occurring among `b 0, ..., b (n-1)`. -/
def IsLeastUnused (n : ℕ) : Prop := b n = sInf {v : ℕ | ∀ j, j < n → b j ≠ v}

theorem main :
    (Function.Bijective b → ∀ n, LateBird n ↔ IsLeastUnused n) ∧
      ({n : ℕ | IsLeastUnused n}.Finite ↔ ¬ Function.Bijective b) := by
  sorry

end OMA.S_oeis_a268494
