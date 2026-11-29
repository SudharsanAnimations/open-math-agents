import Mathlib

/-!
# OEIS A166051: Nonsquare 4n+1 with nonnegative partial sums of Jacobi symbols

Source: https://oeis.org/A166051
Credit: Sudharsan Rajendiran

A166051 lists the nonsquare integers of the form `4n+1` for which `Sum_{i=1..u} J(i, 4n+1)` is
never negative for any `u` in the range `[1, 2n]`, where `J(i, k)` is the Jacobi symbol. The data is
`5, 13, 21, 37, 85, 93, 165`. The entry (Antti Karttunen) conjectures that there are no more terms
after 165 (checked up to 1162045). We state that the integers with this property are exactly the
seven listed ones.

Conventions: `m = 4n+1` is expressed as `m % 4 = 1` (so `2n = m / 2`); nonsquare is `¬ IsSquare m`;
the Jacobi symbol is Mathlib's `jacobiSym (i : ℤ) m`.
-/

namespace OMA.S_oeis_a166051

/-- The property defining A166051. -/
def P (m : ℕ) : Prop :=
  m % 4 = 1 ∧ ¬ IsSquare m ∧
    ∀ u : ℕ, 1 ≤ u → u ≤ m / 2 → 0 ≤ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) m

/-- The seven known terms of A166051. -/
def known : Finset ℕ := {5, 13, 21, 37, 85, 93, 165}

theorem main : ∀ m : ℕ, P m ↔ m ∈ known := by
  sorry

end OMA.S_oeis_a166051
