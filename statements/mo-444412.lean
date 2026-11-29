import Mathlib

/-!
# MathOverflow 444412: Is weak Strassen Conjecture true?

Source: https://mathoverflow.net/questions/444412
Credit: Sudharsan Rajendiran

Strassen conjectured that tensor rank is additive under direct sums,
`rank(T₁ ⊕ T₂) = rank(T₁) + rank(T₂)`; Shitov showed this fails in general. Trivially
`rank(T₁ ⊕ T₂) ≥ max(rank T₁, rank T₂) ≥ (rank T₁ + rank T₂) / 2`. The asker poses the weak
Strassen conjecture: there is a constant `ε > 0` such that for all tensors `T₁` and `T₂`,
`rank(T₁ ⊕ T₂) ≥ (1/2 + ε) (rank T₁ + rank T₂)`. We state it.

Conventions: the question does not name the field; we work over `ℂ`, the setting of Shitov's
counterexample. A three-way tensor of format `a × b × c` is a function
`Fin a → Fin b → Fin c → ℂ`; it has rank at most `r` if it is a sum of `r` tensors of the form
`(i, j, k) ↦ u i * v j * w k`, and its rank is the least such `r`. The direct sum `T₁ ⊕ T₂` is the
block-diagonal tensor on the index sets `Fin a₁ ⊕ Fin a₂`, `Fin b₁ ⊕ Fin b₂`, `Fin c₁ ⊕ Fin c₂`.
-/

namespace OMA.S_mo_444412

/-- The tensor rank of a three-way tensor over finite index types. -/
noncomputable def tensorRank {α β γ : Type*} (T : α → β → γ → ℂ) : ℕ :=
  sInf {r : ℕ | ∃ (u : Fin r → α → ℂ) (v : Fin r → β → ℂ) (w : Fin r → γ → ℂ),
    T = fun i j k => ∑ s : Fin r, u s i * v s j * w s k}

/-- The direct sum (block-diagonal tensor) of two three-way tensors. -/
def dsum {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*} (T₁ : α₁ → β₁ → γ₁ → ℂ) (T₂ : α₂ → β₂ → γ₂ → ℂ) :
    α₁ ⊕ α₂ → β₁ ⊕ β₂ → γ₁ ⊕ γ₂ → ℂ
  | Sum.inl i, Sum.inl j, Sum.inl k => T₁ i j k
  | Sum.inr i, Sum.inr j, Sum.inr k => T₂ i j k
  | _, _, _ => 0

theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (T₁ : Fin a₁ → Fin b₁ → Fin c₁ → ℂ)
      (T₂ : Fin a₂ → Fin b₂ → Fin c₂ → ℂ),
      (1 / 2 + ε) * ((tensorRank T₁ : ℝ) + (tensorRank T₂ : ℝ)) ≤ (tensorRank (dsum T₁ T₂) : ℝ) := by
  sorry

end OMA.S_mo_444412
