import Mathlib

/-!
# The minimum equal-weight spherical 4-design on the two-sphere has 12 points

Source: https://arxiv.org/abs/2609.31689
Credit: Sudharsan Rajendiran

Finite-Defect Rigidity and the Minimum Spherical 4-Design on the Two-Sphere (arXiv 2609.31689).
The abstract states that every equal-weight spherical `4`-design on `𝕊²` has at least twelve
points, and since the regular icosahedron is a spherical `5`-design this determines the exact
minimum `N₄(𝕊²) = 12` (equivalently, no such design has `9`, `10` or `11` points).

Conventions: `𝕊²` is the unit sphere of `EuclideanSpace ℝ (Fin 3)`, with the surface measure
`volume.toSphere` from Mathlib. A finite nonempty set `X ⊆ 𝕊²` is an equal-weight spherical
`t`-design if for every real polynomial `p` in the three coordinates of total degree at most `t`,
the average of `p` over `X` (each point with weight `1 / |X|`) equals the average of `p` over
`𝕊²` with respect to the surface measure. The statement says that `12` is the least
cardinality of such a `4`-design.
-/

namespace OMA.S_arxiv_2609_31689

open MeasureTheory

/-- The unit two-sphere in `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The surface measure on the unit two-sphere. -/
noncomputable abbrev sphereMeasure : Measure S2 :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- Evaluation of a polynomial in the three coordinates at a point of the sphere. -/
noncomputable def evalAt (p : MvPolynomial (Fin 3) ℝ) (x : S2) : ℝ :=
  MvPolynomial.eval (fun i => (x : EuclideanSpace ℝ (Fin 3)).ofLp i) p

/-- `X` is an equal-weight spherical `t`-design on the two-sphere. -/
def IsSphericalDesign (t : ℕ) (X : Finset S2) : Prop :=
  X.Nonempty ∧ ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ t →
    (∑ x ∈ X, evalAt p x) / (X.card : ℝ) = ⨍ x, evalAt p x ∂sphereMeasure

/-- The minimum number of points of an equal-weight spherical `4`-design on `𝕊²` is `12`. -/
theorem main : IsLeast {N : ℕ | ∃ X : Finset S2, X.card = N ∧ IsSphericalDesign 4 X} 12 := by sorry

end OMA.S_arxiv_2609_31689
