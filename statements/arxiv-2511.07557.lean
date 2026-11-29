import Mathlib

/-!
# Non-differentiability of the dimension of Sturmian spectra

Source: https://arxiv.org/abs/2511.07557

Credit: Sudharsan Rajendiran

The abstract of arXiv:2511.07557 (On the Regularity of the Dimension of Cookie-Cutter-Like Sets)
says its results support a conjecture that the Hausdorff dimension of the spectrum of a Sturmian
Hamiltonian, in general, does not have to be differentiable as a function of the coupling constant.

Formalization conventions.
* The Sturmian Hamiltonian with frequency `α` (irrational, in `(0,1)`), coupling `λ` and phase `0`
  acts on `ℓ²(ℤ)` by `(H ψ)(n) = ψ(n+1) + ψ(n-1) + λ v(n) ψ(n)` with
  `v(n) = 1` if the fractional part of `n α` lies in `[1-α, 1)` and `v(n) = 0` otherwise.
  (For irrational `α` the spectrum does not depend on the phase.)
* `H` is bounded and self-adjoint with real coefficients, so its spectrum equals its approximate
  point spectrum, and approximate eigenvectors may be taken real and finitely supported
  (finitely supported vectors are dense). We therefore define the spectrum as the set of `E` such
  that for every `ε > 0` there is a nonzero real `ψ` supported in `[-N, N]` for some `N` with
  `‖(H - E) ψ‖ < ε ‖ψ‖`.
* The conjecture (in general, not differentiable) is stated as: there exist an irrational
  frequency `α ∈ (0,1)` and a coupling `λ₀ > 0` at which the map `λ ↦ dim_H σ(H_{λ,α})`
  is not differentiable.
-/

namespace OMA.S_arxiv_2511_07557

/-- The Sturmian potential `v(n) = χ_[1-α,1)(fract (n α))`. -/
noncomputable def sturm (α : ℝ) (n : ℤ) : ℝ :=
  if 1 - α ≤ Int.fract ((n : ℝ) * α) then 1 else 0

/-- The Sturmian Hamiltonian applied to a function `ψ : ℤ → ℝ`. -/
noncomputable def ham (lam α : ℝ) (ψ : ℤ → ℝ) (n : ℤ) : ℝ :=
  ψ (n + 1) + ψ (n - 1) + lam * sturm α n * ψ n

/-- The spectrum of the Sturmian Hamiltonian, as its approximate point spectrum tested on
finitely supported real vectors (supported in `[-N, N]`). -/
def spec (lam α : ℝ) : Set ℝ :=
  {E | ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (ψ : ℤ → ℝ),
    (∀ n : ℤ, n ∉ Finset.Icc (-(N : ℤ)) N → ψ n = 0) ∧
    0 < (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ψ n ^ 2) ∧
    (∑ n ∈ Finset.Icc (-(N : ℤ) - 1) (N + 1), (ham lam α ψ n - E * ψ n) ^ 2) <
      ε ^ 2 * (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ψ n ^ 2)}

/-- The Hausdorff dimension of the spectrum, as a real number. -/
noncomputable def dimSpec (α : ℝ) (lam : ℝ) : ℝ :=
  (dimH (spec lam α)).toReal

theorem main : ∃ α : ℝ, Irrational α ∧ 0 < α ∧ α < 1 ∧
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ¬ DifferentiableAt ℝ (dimSpec α) lam₀ := by
  sorry

end OMA.S_arxiv_2511_07557
