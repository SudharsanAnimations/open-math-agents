import Mathlib

/-!
# Is the range of a probability-valued random variable with the variation topology separable?

Source: https://mathoverflow.net/questions/450262
Credit: Sudharsan Rajendiran

Let `X` and `Y` be uncountable Polish spaces, `Δ(Y)` the Borel probability measures on `Y` with the
Borel σ-algebra induced by the total variation distance, and `g : X → Δ(Y)` Borel measurable.
The asker asks whether `g(X)` is separable, and states the intuition that the variation topology is
so fine that Borel measurable functions with nonseparable range cannot exist. We state this
suggested positive answer to the main question (not the weaker almost-everywhere variant).

Formalization conventions:
* `tv μ ν` is the variation distance `sup_A |μ A - ν A|` over measurable sets `A`.
* A set `U ⊆ Δ(Y)` is variation-open if every point of `U` has a `tv`-ball around it inside `U`.
  `g` is Borel measurable for the variation Borel σ-algebra iff preimages of variation-open sets
  are measurable, since these sets generate that σ-algebra.
* `g(X)` is separable iff some countable `D ⊆ X` has `g(D)` dense in `g(X)` for `tv` (a separable
  metric subspace has a countable dense subset of itself, which lifts to `X`).
-/

namespace OMA.S_mo_450262

open MeasureTheory

/-- The total variation distance between two probability measures. -/
noncomputable def tv {Y : Type} [MeasurableSpace Y] (μ ν : ProbabilityMeasure Y) : ℝ :=
  ⨆ A : {A : Set Y // MeasurableSet A},
    |((μ : Measure Y) A.1).toReal - ((ν : Measure Y) A.1).toReal|

/-- A set of probability measures that is open for the total variation distance. -/
def IsTVOpen {Y : Type} [MeasurableSpace Y] (U : Set (ProbabilityMeasure Y)) : Prop :=
  ∀ μ ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ ν : ProbabilityMeasure Y, tv μ ν < ε → ν ∈ U

/-- `g` is Borel measurable for the Borel σ-algebra of the variation topology. -/
def IsTVBorel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (g : X → ProbabilityMeasure Y) : Prop :=
  ∀ U : Set (ProbabilityMeasure Y), IsTVOpen U → MeasurableSet (g ⁻¹' U)

/-- The range of `g` is separable for the total variation distance. -/
def HasTVSeparableRange {X Y : Type} [MeasurableSpace Y] (g : X → ProbabilityMeasure Y) : Prop :=
  ∃ D : Set X, D.Countable ∧ ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ d ∈ D, tv (g x) (g d) < ε

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y],
      Uncountable X → Uncountable Y →
      ∀ g : X → ProbabilityMeasure Y, IsTVBorel g → HasTVSeparableRange g := by
  sorry

end OMA.S_mo_450262
