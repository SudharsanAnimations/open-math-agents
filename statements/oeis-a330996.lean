import Mathlib

/-!
# OEIS A330996: Nearest integer to A000041(n)/A000009(n)

Source: https://oeis.org/A330996
Credit: Sudharsan Rajendiran

A330996(n) (offset 0) is the nearest integer to `P(n)/Q(n)`, where `P(n)` = A000041(n) is the number
of partitions of `n` and `Q(n)` = A000009(n) the number of partitions of `n` into distinct parts
(1, 1, 2, 2, 2, 2, 3, 3, 4, ...). The entry conjectures that this sequence is nondecreasing, and
more generally that the rational sequence `P(n)/Q(n)` is nondecreasing for `n > 5`. We state both,
as a conjunction.

Conventions: `P n` is the number of `Nat.Partition n`, `Q n` the number of those with pairwise
distinct parts (`parts.Nodup`). Ties occur (`P(3)/Q(3) = 3/2`, `P(4)/Q(4) = 5/2`); the data follow
the Mathematica program, whose `Round` sends a half-integer to the even neighbour
(`a(4) = 2`), so the nearest integer is defined with that convention.
-/

namespace OMA.S_oeis_a330996

/-- A000041(n): the number of partitions of `n`. -/
def P (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- A000009(n): the number of partitions of `n` into distinct parts. -/
def Q (n : ℕ) : ℕ := ((Finset.univ : Finset (Nat.Partition n)).filter fun p => p.parts.Nodup).card

/-- Nearest integer to `r`, halves rounded to the even neighbour. -/
def nearest (r : ℚ) : ℤ :=
  if Int.fract r < 1 / 2 then ⌊r⌋
  else if 1 / 2 < Int.fract r then ⌊r⌋ + 1
  else if Even ⌊r⌋ then ⌊r⌋ else ⌊r⌋ + 1

/-- A330996(n): the nearest integer to `P(n)/Q(n)`. -/
def a (n : ℕ) : ℤ := nearest ((P n : ℚ) / Q n)

theorem main :
    Monotone a ∧ ∀ n : ℕ, 5 < n → (P n : ℚ) / Q n ≤ (P (n + 1) : ℚ) / Q (n + 1) := by
  sorry

end OMA.S_oeis_a330996
