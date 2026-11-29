import Mathlib

/-!
# MathOverflow 457683: Is the global solution to this ODE bounded?

Source: https://mathoverflow.net/questions/457683
Credit: Sudharsan Rajendiran

Consider the Kuramoto-type system `θᵢ' = -∑ⱼ Aᵢⱼ sin(θᵢ - θⱼ)` for `i = 1, …, n`, where `A` is
the adjacency matrix of a connected simple graph. The asker asks whether every global solution
is bounded, i.e. for every initial condition `θ(0) ∈ ℝⁿ` there is `M ≥ 0` with `‖θ(t)‖ ≤ M` for all
`t ≥ 0`, and conjectures (from numerical experiments) that this is so. We state this conjecture.

Conventions: the graph is a connected `SimpleGraph (Fin n)` and `Aᵢⱼ = 1` if `i` and `j` are
adjacent, `0` otherwise. The vector field is globally Lipschitz, so every initial condition has a
unique solution defined on all of `ℝ`; we quantify over all differentiable `θ : ℝ → (Fin n → ℝ)`
solving the system on `ℝ` and claim boundedness on `[0, ∞)` (sup norm on `Fin n → ℝ`).
-/

namespace OMA.S_mo_457683

/-- The Kuramoto vector field of the graph `G`. -/
noncomputable def field {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -∑ j : Fin n, G.adjMatrix ℝ i j * Real.sin (θ i - θ j)

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      ∀ θ : ℝ → (Fin n → ℝ), (∀ t : ℝ, HasDerivAt θ (field G (θ t)) t) →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖θ t‖ ≤ M := by
  sorry

end OMA.S_mo_457683
