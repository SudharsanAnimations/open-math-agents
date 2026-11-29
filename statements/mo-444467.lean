import Mathlib

/-!
# Monotonicity in α of the Fourier transform of the unit-variance power-exponential density

Source: https://mathoverflow.net/questions/444467
Credit: Sudharsan Rajendiran

For `0 < α ≤ 2` let
`f_α(x) = φ₁(α) · exp(-|x|^α / φ₂(α))` with
`φ₁(α) = (α/2) · Γ(3/α)^(1/2) / Γ(1/α)^(3/2)` and `φ₂(α) = (Γ(1/α) / Γ(3/α))^(α/2)`
(the power-exponential density normalised to mean 0 and variance 1). The question asks to show
that the Fourier transforms satisfy `F_{α₁}(ω) ≥ F_{α₂}(ω)` for all `0 < α₁ ≤ α₂ ≤ 2` and all real
`ω`. The question (whose updates ask auxiliary variants, one of which was answered negatively)
has no answer for this main claim; we state it.

Conventions:
* `f_α` is even, so its Fourier transform is real and equals `∫ f_α(x) cos(ω x) dx`; any other
  normalisation of the frequency variable (such as `2πω`) gives an equivalent statement, since the
  claim is for all real `ω`.
* The question writes `0 < α < 2` in the definition but `α₂ ≤ 2` in the claim; the formula makes
  sense at `α = 2` (the standard Gaussian), so we allow `0 < α₁ ≤ α₂ ≤ 2`.
* `|x|^α` is the real power `Real.rpow`; `Γ` is `Real.Gamma`.
-/

namespace OMA.S_mo_444467

/-- `φ₁(α) = (α/2) Γ(3/α)^(1/2) / Γ(1/α)^(3/2)`. -/
noncomputable def φ₁ (α : ℝ) : ℝ :=
  α / 2 * (Real.Gamma (3 / α) ^ (1 / 2 : ℝ) / Real.Gamma (1 / α) ^ (3 / 2 : ℝ))

/-- `φ₂(α) = (Γ(1/α) / Γ(3/α))^(α/2)`. -/
noncomputable def φ₂ (α : ℝ) : ℝ :=
  (Real.Gamma (1 / α) / Real.Gamma (3 / α)) ^ (α / 2)

/-- The density `f_α(x) = φ₁(α) exp(-|x|^α / φ₂(α))`. -/
noncomputable def f (α x : ℝ) : ℝ :=
  φ₁ α * Real.exp (-(|x| ^ α) / φ₂ α)

/-- Fourier transform of the even function `f_α`: `F_α(ω) = ∫ f_α(x) cos(ω x) dx`. -/
noncomputable def F (α ω : ℝ) : ℝ :=
  ∫ x : ℝ, f α x * Real.cos (ω * x)

/-- MathOverflow 444467: `F_{α₁}(ω) ≥ F_{α₂}(ω)` whenever `0 < α₁ ≤ α₂ ≤ 2`. -/
theorem main : ∀ α₁ α₂ ω : ℝ, 0 < α₁ → α₁ ≤ α₂ → α₂ ≤ 2 → F α₂ ω ≤ F α₁ ω := by
  sorry

end OMA.S_mo_444467
