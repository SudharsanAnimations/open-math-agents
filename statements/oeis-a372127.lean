import Mathlib

/-!
# OEIS A372127: lexicographically earliest distinct sequence with a(2n+2) = lcm(a(2n+1), a(n+1))

Source: https://oeis.org/A372127
Credit: Sudharsan Rajendiran

A372127 is the lexicographically earliest sequence of distinct positive integers such that for any
n > 0, a(2*n+2) = LCM(a(2*n+1), a(n+1)) (offset 1). The entry conjectures that this sequence is a permutation
of the positive integers. We state this as a bijection from the indices n ≥ 1 onto the positive
integers.

Conventions: a(1) and a(2) are unconstrained, so lexicographic minimality gives a(1) = 1 and
a(2) = 2. For n ≥ 1 the pair (a(2n+1), a(2n+2)) is determined by a(2n+1), with
a(2n+2) = lcm x y for y = a(n+1). Lexicographic minimality is therefore the greedy rule: a(2n+1)
is the least positive x such that x and lcm x y are both new and differ from each other (this never
blocks later choices, since only the values already placed are excluded). The list terms k
holds a(1), ..., a(2k+2) in order, and a n reads position n - 1 of terms n (value a 0 = 0 is junk).
We checked that this definition reproduces the first 10000 terms of the b-file.
-/

namespace OMA.S_oeis_a372127

/-- The value forced at index 2n+2 from x = a(2n+1) and y = a(n+1): the least common multiple. -/
def op (x y : ℕ) : ℕ := Nat.lcm x y

/-- Given the terms L = [a(1), ..., a(2n)] and y = a(n+1), the greedy choice of a(2n+1): the least
positive x such that x and op x y are both new and distinct. -/
noncomputable def next (L : List ℕ) (y : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ x ∉ L ∧ op x y ∉ L ∧ op x y ≠ x}

/-- terms k = [a(1), ..., a(2k+2)]. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 =>
    let L := terms k
    let x := next L (L.getD (k + 1) 0)
    L ++ [x, op x (L.getD (k + 1) 0)]

/-- A372127(n) for n ≥ 1 (a 0 = 0 is junk). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- Conjecture: A372127 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a372127
