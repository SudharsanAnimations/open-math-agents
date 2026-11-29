import Mathlib

/-!
# Number of classes mod p represented by b₁sⁿ⁻¹ + ⋯ + bₙ where ordₚ(s) = n

Source: https://mathoverflow.net/questions/245144
Credit: Sudharsan Rajendiran

Let n ≥ 3 and p a prime with n ∣ p - 1, and let s have multiplicative order n modulo p.
Let a₁, …, a₂ₙ₋₁ ∈ ℤ/pℤ be such that every class occurs at most n - 1 times among them.
A valid operation chooses n of the aᵢ (distinct positions) and puts them, in some order, as
b₁, …, bₙ into b₁sⁿ⁻¹ + b₂sⁿ⁻² + ⋯ + bₙ. The asker shows that cyclic permutations already give
n classes (or only 0), proves the case n = 3, and wants to show that valid operations always
reach at least n + 1 classes mod p. We state this expected answer.

Conventions: a choice of n positions in some order is an embedding σ : Fin n ↪ Fin (2n-1),
with b_(k+1) = a (σ k) multiplied by s^(n-1-k) for k = 0, …, n-1.
-/

namespace OMA.S_mo_245144

/-- The classes reached by valid operations. -/
noncomputable def reached (n p : ℕ) (s : ZMod p) (a : Fin (2 * n - 1) → ZMod p) : Finset (ZMod p) :=
  Finset.univ.image (fun σ : Fin n ↪ Fin (2 * n - 1) =>
    ∑ k : Fin n, a (σ k) * s ^ (n - 1 - (k : ℕ)))

theorem main :
    ∀ (n p : ℕ), 3 ≤ n → p.Prime → n ∣ p - 1 → ∀ (s : ZMod p), orderOf s = n →
      ∀ (a : Fin (2 * n - 1) → ZMod p),
        (∀ c : ZMod p, (Finset.univ.filter (fun i => a i = c)).card ≤ n - 1) →
        n + 1 ≤ (reached n p s a).card := by
  sorry

end OMA.S_mo_245144
