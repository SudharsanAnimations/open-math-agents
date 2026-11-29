import Mathlib

/-!
# MO 329937: uniformity of non-(n-1)-colorable linear intersection structures

Source: https://mathoverflow.net/questions/329937
Credit: Sudharsan Rajendiran

For an integer `n > 1`, a family `L` of subsets of `[n]` is a linear intersection structure if
`|L_1 ∩ L_2| ≤ 1` for all distinct `L_1, L_2 ∈ L`. A map `c : L → [k]` is a coloring if
`c(L_1) ≠ c(L_2)` whenever `L_1 ≠ L_2` intersect. The question asks: if `L` is not
`(n-1)`-colorable and `|L| > 2` for every member, must all members of `L` have the same size?
We state the affirmative answer. (An answer notes that this would imply the
Erdős-Faber-Lovász conjecture for all `n`.)

Conventions: `[n]` is `Fin n` and `L` is a `Finset (Finset (Fin n))` (so members are distinct
sets). A `k`-coloring is a map `Finset (Fin n) → Fin k` whose restriction to `L` is a coloring.
-/

namespace OMA.S_mo_329937

/-- `L` is a linear intersection structure. -/
def IsLinear {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1

/-- `L` is `k`-colorable. -/
def Colorable {n : ℕ} (L : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ c : Finset (Fin n) → Fin k, ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

theorem main :
    ∀ n : ℕ, 1 < n → ∀ L : Finset (Finset (Fin n)), IsLinear L →
      ¬ Colorable L (n - 1) → (∀ A ∈ L, 2 < A.card) →
      ∀ A ∈ L, ∀ B ∈ L, A.card = B.card := by
  sorry

end OMA.S_mo_329937
