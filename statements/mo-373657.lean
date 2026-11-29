import Mathlib

/-!
# Binary law on pairs of finite unions of segments (MathOverflow 373657)

Source: https://mathoverflow.net/questions/373657
Credit: Sudharsan Rajendiran

Let `U` be the set of all nonempty subsets of `[0,1]` that are a union of finitely many closed
intervals, where a single point does not count as an interval. The question asks whether there
is a function `f : U × U → U` such that for all `A, B ∈ U`:
(a) `f(A,B) = f(B,A)`;
(b) `f(A,B)` has Lebesgue measure less than `0.0001`;
(c) `f(A,B) ∩ A` has positive measure;
(d) the measure of `f(X,B) ∩ A` (as a function of `X ∈ U`) is maximised at `X = A`.

The asker guesses that the answer is no; there is no answer on the thread. We state the negative
answer (the asker's guess): no such function exists.

Conventions: closed intervals are `[a, b]` with `0 ≤ a < b ≤ 1`, a finite nonempty family of them
is given by a nonempty finset of endpoint pairs, and lengths are Lebesgue measure `volume` on `ℝ`.
Maximised at `X = A` means `|f(X,B) ∩ A| ≤ |f(A,B) ∩ A|` for every `X ∈ U`.
-/

namespace OMA.S_mo_373657

open MeasureTheory

/-- `S` is a finite union of (at least one) nondegenerate closed subintervals of `[0,1]`. -/
def IsFinUnionSeg (S : Set ℝ) : Prop :=
  ∃ s : Finset (ℝ × ℝ), s.Nonempty ∧ (∀ p ∈ s, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
    S = ⋃ p ∈ s, Set.Icc p.1 p.2

/-- The set `U` of nonempty finite unions of nondegenerate closed intervals in `[0,1]`. -/
abbrev U := {S : Set ℝ // IsFinUnionSeg S}

/-- Negative answer (the asker's guess): there is no symmetric `f : U × U → U` with
`|f(A,B)| < 0.0001`, `|f(A,B) ∩ A| > 0`, and `X ↦ |f(X,B) ∩ A|` maximised at `X = A`. -/
theorem main : ¬ ∃ f : U → U → U,
    (∀ A B : U, f A B = f B A) ∧
    (∀ A B : U, volume (f A B).1 < ENNReal.ofReal (1 / 10000)) ∧
    (∀ A B : U, 0 < volume ((f A B).1 ∩ A.1)) ∧
    (∀ A B X : U, volume ((f X B).1 ∩ A.1) ≤ volume ((f A B).1 ∩ A.1)) := by sorry

end OMA.S_mo_373657
