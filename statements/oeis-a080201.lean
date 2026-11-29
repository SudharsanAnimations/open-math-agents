import Mathlib

/-!
# OEIS A080201: numbers that are not differences of terms of the Mian-Chowla variant A051788

Source: https://oeis.org/A080201
Credit: Sudharsan Rajendiran

A051788 is the greedy sequence a(1) = 1, a(2) = 3 and, for n > 2, a(n) is the least value
greater than a(n-1) such that all pairwise differences of a(1), ..., a(n) are distinct.
A080201 lists the numbers that never occur as a difference a(j) - a(i) of two terms. The entry
remarks that its terms are only conjectures (they were checked against the terms of A051788 up to
4 * 10^6), i.e. it is conjectured that each listed number never occurs as a difference.

Reading chosen: the entry lists the first 22 such numbers, so we state that the numbers in
`[1, 188]` that never occur as a difference are exactly the 22 listed terms. (Every other number in
`[1, 188]` does occur as a difference of terms below 4 * 10^6; we checked this numerically, so the
content of the claim is that the listed numbers never occur.)

Conventions: `terms k` is the list of the first `k + 2` terms; the set in `next` is nonempty since
any value larger than twice the last term keeps all differences distinct, so `sInf` picks the
least admissible value. `a n` is A051788(n) for `n ≥ 1`.
-/

namespace OMA.S_oeis_a080201

/-- All pairwise differences (larger minus smaller) of elements of `l` are distinct. -/
def DistinctDiffs (l : List ℕ) : Prop :=
  ∀ p ∈ l, ∀ q ∈ l, ∀ r ∈ l, ∀ s ∈ l, p < q → r < s → q - p = s - r → p = r ∧ q = s

/-- The least value larger than the last element keeping all differences distinct. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | l.getLastD 0 < m ∧ DistinctDiffs (l ++ [m])}

/-- The first `k + 2` terms of A051788. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 3]
  | k + 1 => terms k ++ [next (terms k)]

/-- A051788(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- The numbers in `[1, 188]` that are not differences of two terms of A051788 are exactly the
listed terms of A080201. -/
theorem main :
    {x : ℕ | 1 ≤ x ∧ x ≤ 188 ∧ ¬ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ a j = a i + x} =
      ({49, 50, 71, 72, 76, 82, 90, 93, 95, 96, 119, 128, 139, 143, 152, 162, 172, 173, 180,
        182, 185, 188} : Set ℕ) := by
  sorry

end OMA.S_oeis_a080201
