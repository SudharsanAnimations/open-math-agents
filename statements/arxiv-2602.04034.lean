import Mathlib

/-!
# arXiv 2602.04034: finitely many clonoids between finite modules iff coprime orders

Source: https://arxiv.org/abs/2602.04034
Credit: Sudharsan Rajendiran

Clonoids are sets of finitary operations from one algebraic structure to another that are closed
under composition with the term operations of both structures. The authors conjecture that for finite
modules `A` and `B` there are only finitely many clonoids from `A` to `B` if and only if `A` and `B`
have coprime orders (they confirm it for a broad class of `A`, e.g. finite vector spaces).

Conventions: `A` is a finite module over a ring `R` and `B` a finite module over a ring `S`. An
`n`-ary operation from `A` to `B` is a map `(Fin n → A) → B`. The term operations of a module are
exactly the linear combinations `x ↦ ∑ i, r i • x i`. A clonoid is a family `C n` of sets of `n`-ary
operations closed under composition on the left with term operations of `B` (linear combinations
with coefficients in `S` of members of `C n`) and on the right with term operations of `A`
(substituting linear combinations of the variables, with coefficients in `R`).
-/

namespace OMA.S_arxiv_2602_04034

/-- `C` is a clonoid from the `R`-module `A` to the `S`-module `B`. -/
def IsClonoid (R S A B : Type) [Ring R] [Ring S] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module S B] (C : (n : ℕ) → Set ((Fin n → A) → B)) : Prop :=
  (∀ (n m : ℕ) (f : Fin m → (Fin n → A) → B), (∀ i, f i ∈ C n) →
      ∀ s : Fin m → S, (fun x => ∑ i, s i • f i x) ∈ C n) ∧
  (∀ (m n : ℕ) (f : (Fin m → A) → B), f ∈ C m →
      ∀ r : Fin m → Fin n → R, (fun x => f (fun j => ∑ i, r j i • x i)) ∈ C n)

theorem main :
    ∀ (R S A B : Type) [Ring R] [Ring S] [AddCommGroup A] [Module R A] [Fintype A]
      [AddCommGroup B] [Module S B] [Fintype B],
      {C : (n : ℕ) → Set ((Fin n → A) → B) | IsClonoid R S A B C}.Finite ↔
        Nat.Coprime (Fintype.card A) (Fintype.card B) := by
  sorry

end OMA.S_arxiv_2602_04034
