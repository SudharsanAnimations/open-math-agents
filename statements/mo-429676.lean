import Mathlib

/-!
# MathOverflow 429676: unbounded gradient flow with bounded forward Euler discretisations

Source: https://mathoverflow.net/questions/429676
Credit: Sudharsan Rajendiran

Guy and Misiurewicz (Euler approximations can destroy unbounded solutions, Fasc. Math. 44 (2010))
constructed ODEs `x' = F(x)` with an unbounded forward solution whose forward Euler schemes
`x_n = x_(n-1) + ε F(x_(n-1))` have only bounded solutions for all sufficiently small `ε > 0`, but none
of their examples is a gradient field. The asker asks whether this can happen for `F = ∇G` and guesses
that it can. We state the asker's guess.

Conventions: the space is `ℝ^d` (`EuclideanSpace ℝ (Fin d)`), the potential `G` is of class `C^2`
(so the vector field `∇G` is `C^1` and the ODE is well posed). An unbounded solution is a solution of
`x' = ∇G(x)` on `[0, ∞)` or on some `[0, T)` (allowing finite-time blow-up) whose image is unbounded.
The Euler schemes have only bounded solutions: there is `ε₀ > 0` such that for every step
`0 < ε < ε₀` and every starting point the Euler orbit is bounded.
-/

namespace OMA.S_mo_429676

/-- One forward Euler step with step size `ε` for the gradient flow of `G`. -/
noncomputable def eulerStep {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y + ε • gradient G y

theorem main :
    ∃ (d : ℕ) (G : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 G ∧
      (∃ (I : Set ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)),
        (I = Set.Ici 0 ∨ ∃ T : ℝ, 0 < T ∧ I = Set.Ico 0 T) ∧
        (∀ t ∈ I, HasDerivWithinAt x (gradient G (x t)) I t) ∧
        ¬ Bornology.IsBounded (x '' I)) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∀ y₀ : EuclideanSpace ℝ (Fin d),
          Bornology.IsBounded (Set.range fun n : ℕ => (eulerStep G ε)^[n] y₀) := by
  sorry

end OMA.S_mo_429676
