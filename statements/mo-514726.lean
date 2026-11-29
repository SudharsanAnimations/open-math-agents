import Mathlib

/-!
# Every finite non-solvable group has two non-trivial elements conjugate to each other and to their commutator

Source: https://mathoverflow.net/questions/514726

Credit: Sudharsan Rajendiran

Motivated by Barrington's theorem, the asker says a finite group `G` has PROPERTY if it
contains non-trivial elements `x`, `y` such that `x`, `y` and `x y x⁻¹ y⁻¹` are pairwise
conjugate in `G` (for example two suitable 5-cycles in `S₅`). A group with PROPERTY is
not solvable, and the asker asks about the converse: does every finite non-solvable group
have PROPERTY? The asker verified it for all non-solvable groups of order less than 500
and for `A₅`, `SL(2,5)`, `PSL(2,7)`, `PSL(3,3)`, `M₁₁` and `Sz(8)`. No answer has been
posted; we state the affirmative direction supported by this evidence.

Formalization conventions.
* `G` is a finite group (`Finite G`); non-solvable is `¬ Group.IsSolvable G`.
* The commutator is written out as `x * y * x⁻¹ * y⁻¹`, matching the question.
* Pairwise conjugacy is expressed with `IsConj`.
-/

namespace OMA.S_mo_514726

/-- PROPERTY: there are non-trivial `x`, `y` with `x`, `y`, `x * y * x⁻¹ * y⁻¹` pairwise conjugate. -/
def HasProperty (G : Type) [Group G] : Prop :=
  ∃ x y : G, x ≠ 1 ∧ y ≠ 1 ∧ IsConj x y ∧ IsConj x (x * y * x⁻¹ * y⁻¹) ∧
    IsConj y (x * y * x⁻¹ * y⁻¹)

theorem main :
    ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → HasProperty G := by
  sorry

end OMA.S_mo_514726
