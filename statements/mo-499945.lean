import Mathlib

/-!
# Linear independence of compositions σ(p₁), …, σ(p_k)

Source: https://mathoverflow.net/questions/499945
Credit: Sudharsan Rajendiran

The asker wants to prove the following claim (no answer settles it). Let k, d ≥ 1. There exist
r ≥ 1 (depending on k and d) and a Zariski open set U ⊆ ℝ^(r+1) such that for every real univariate
polynomial σ of degree r whose coefficient vector lies in U, and all distinct non-constant
p₁, …, p_k ∈ ℝ[x₁, …, x_d], the polynomials σ(p₁), …, σ(p_k) are linearly independent over ℝ.

Formalization conventions:
* A Zariski open subset of ℝ^(r+1) = (Fin (r+1) → ℝ) is the non-vanishing locus of some set S of
  polynomials in r+1 variables. We require U to be NONEMPTY (otherwise the claim is vacuous;
  this is clearly the intended reading).
* σ has coefficient vector c ∈ U, i.e. σ = ∑ i, c i X^i, and degree exactly r is the hypothesis
  that the leading coefficient c r is nonzero.
* σ(p) is `Polynomial.aeval p σ`; non-constant means positive total degree; distinct means
  the family p is injective.
-/

namespace OMA.S_mo_499945

open Polynomial

/-- U is Zariski open in ℝ^n: the complement of the common zero set of a set of polynomials. -/
def IsZariskiOpen {n : ℕ} (U : Set (Fin n → ℝ)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) ℝ), U = {c | ∃ f ∈ S, MvPolynomial.eval c f ≠ 0}

/-- The univariate polynomial with coefficient vector c. -/
noncomputable def polyOf {r : ℕ} (c : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (r + 1), Polynomial.C (c i) * X ^ (i : ℕ)

theorem main :
    ∀ k d : ℕ, 1 ≤ k → 1 ≤ d →
      ∃ r : ℕ, 1 ≤ r ∧ ∃ U : Set (Fin (r + 1) → ℝ), IsZariskiOpen U ∧ U.Nonempty ∧
        ∀ c ∈ U, c (Fin.last r) ≠ 0 →
          ∀ p : Fin k → MvPolynomial (Fin d) ℝ, Function.Injective p →
            (∀ i, 0 < (p i).totalDegree) →
              LinearIndependent ℝ (fun i : Fin k => Polynomial.aeval (p i) (polyOf c)) := by
  sorry

end OMA.S_mo_499945
