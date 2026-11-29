import Mathlib

/-!
# Sums and differences of non-orthogonal pairs under the sign form over ℤ/m

Source: https://mathoverflow.net/questions/482432
Credit: Sudharsan Rajendiran

Work in (ℤ/mℤ)^n with the skew-symmetric bilinear form ⟨p, q⟩ = p · S · q, where S is the n × n
matrix with entries +1 above the diagonal, -1 below it and 0 on it (only whether ⟨p, q⟩ is zero
matters, so the overall sign convention of S is irrelevant). For finite sets P, Q of vectors let

  M = { p + q, p - q : p ∈ P, q ∈ Q, ⟨p, q⟩ ≠ 0 }.

The asker conjectures that for odd m > 2, if every p ∈ P has at least one q ∈ Q with ⟨p, q⟩ ≠ 0,
then |M| ≥ |P|. (The asker also mentions an extra condition from their application,
Σ p_k = 1 and Σ q_k = 0, but says it may not be relevant; the conjecture is stated without it.)
-/

namespace OMA.S_mo_482432

/-- The sign matrix S: +1 above the diagonal, -1 below, 0 on the diagonal. -/
def signMat (n : ℕ) (k l : Fin n) (m : ℕ) : ZMod m :=
  if k < l then 1 else if l < k then -1 else 0

/-- The skew-symmetric form p · S · q on (ℤ/mℤ)^n. -/
def form (m n : ℕ) (p q : Fin n → ZMod m) : ZMod m :=
  ∑ k : Fin n, ∑ l : Fin n, signMat n k l m * p k * q l

/-- The set M of sums and differences p ± q over pairs with nonzero form value. -/
def sumDiffSet (m n : ℕ) (P Q : Finset (Fin n → ZMod m)) : Finset (Fin n → ZMod m) :=
  ((P ×ˢ Q).filter (fun pq => form m n pq.1 pq.2 ≠ 0)).biUnion
    (fun pq => {pq.1 + pq.2, pq.1 - pq.2})

theorem main :
    ∀ (m n : ℕ) (P Q : Finset (Fin n → ZMod m)), Odd m → 2 < m →
      (∀ p ∈ P, ∃ q ∈ Q, form m n p q ≠ 0) →
      P.card ≤ (sumDiffSet m n P Q).card := by
  sorry

end OMA.S_mo_482432
