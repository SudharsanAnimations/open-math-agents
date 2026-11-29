import Mathlib

/-!
# MSE 4498168: no non-trivial solutions of A^8 + B^8 = C^8 + D^8

Source: https://math.stackexchange.com/questions/4498168/on-the-eighth-powers-a8b8-c8d8-are-there-non-trivial-solutions-to-it
Credit: Sudharsan Rajendiran

The question recalls the conjecture that the Diophantine equation `A^8 + B^8 = C^8 + D^8` has no
non-trivial solutions, and asks whether there are solutions with `(A, B) ≠ (C, D)`. We state the
conjecture: every solution is trivial.

Conventions: since only eighth powers occur, signs are irrelevant and we take `A, B, C, D : ℕ`.
A solution is trivial when `(C, D)` is `(A, B)` or `(B, A)`. Solutions with a zero entry are
included; they are trivial by Fermat's Last Theorem for exponent 8, so this is no extra restriction.
-/

namespace OMA.S_mse_4498168

/-- A solution of `A^8 + B^8 = C^8 + D^8` is trivial if `(C, D)` equals `(A, B)` or `(B, A)`. -/
def IsTrivial (A B C D : ℕ) : Prop :=
  (C = A ∧ D = B) ∨ (C = B ∧ D = A)

theorem main :
    ∀ A B C D : ℕ, A ^ 8 + B ^ 8 = C ^ 8 + D ^ 8 → IsTrivial A B C D := by
  sorry

end OMA.S_mse_4498168
