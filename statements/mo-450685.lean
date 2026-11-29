import Mathlib

/-!
# A bipartite generalization of the Diophantine m-tuple problem

Source: https://mathoverflow.net/questions/450685
Credit: Sudharsan Rajendiran

The question asks whether there are distinct positive integers `a_1, a_2, a_3, b_1, b_2, b_3` such that
`a_i b_j + 1` is a perfect square for each `i, j ∈ {1, 2, 3}`. The asker reports a computer search
(the largest of the six numbers would have to exceed 50000) and conjectures that no such numbers
exist. We state that expected answer: no such six numbers exist.

Conventions: the six numbers are `a b : Fin 3 → ℕ`, all positive, and pairwise distinct (the family
`Sum.elim a b : Fin 3 ⊕ Fin 3 → ℕ` is injective).
-/

namespace OMA.S_mo_450685

theorem main :
    ¬ ∃ a b : Fin 3 → ℕ, (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧ Function.Injective (Sum.elim a b) ∧
      ∀ i j, IsSquare (a i * b j + 1) := by
  sorry

end OMA.S_mo_450685
