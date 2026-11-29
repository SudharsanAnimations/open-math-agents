import Mathlib

/-!
# OEIS A271228: p-defects of the elliptic curve y^2 = x^3 + 17

Source: https://oeis.org/A271228
Credit: Sudharsan Rajendiran

A271228(n) = p - N(p), where p = prime(n) and N(p) is the number of solutions (x, y) of
y^2 ≡ x^3 + 17 (mod p). Wolfdieter Lang conjectured (stated in A271228 and A271227) that for a
prime p ≡ 1 (mod 3), written as p = A^2 + 3 B^2 with A = A001479(m+1), B = A001480(m+1) (positive
integers), one has a(n) = + or - sqrt(4p - 3 q^2) where q^2 is one of (2B)^2, (A - B)^2,
(A + B)^2 (the three cases are mutually exclusive).

Conventions: we index by the prime p itself rather than by n; solutions are counted as residues 0 ≤ x, y < p. A and B are the positive integers
with p = A^2 + 3 B^2 (unique for p ≡ 1 (mod 3)); the claim d = ± sqrt(4p - 3 q^2) is stated
equivalently as 4p - d^2 = 3 q^2 over ℤ. The three cases are automatically exclusive, since the
three values 2B, |A - B|, A + B are pairwise distinct when p is prime.
-/

namespace OMA.S_oeis_a271228

/-- N(p): the number of pairs (x, y) with 0 ≤ x, y < p and y^2 ≡ x^3 + 17 (mod p). -/
def N (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter
    (fun xy : ℕ × ℕ => ((xy.2 : ℤ) ^ 2 - ((xy.1 : ℤ) ^ 3 + 17)) % (p : ℤ) = 0)).card

/-- The p-defect p - N(p). -/
def d (p : ℕ) : ℤ := (p : ℤ) - (N p : ℤ)

theorem main : ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ A B : ℕ, 0 < A → 0 < B →
    p = A ^ 2 + 3 * B ^ 2 →
    (4 * (p : ℤ) - d p ^ 2 = 3 * (2 * (B : ℤ)) ^ 2 ∨
      4 * (p : ℤ) - d p ^ 2 = 3 * ((A : ℤ) - B) ^ 2 ∨
      4 * (p : ℤ) - d p ^ 2 = 3 * ((A : ℤ) + B) ^ 2) := by
  sorry

end OMA.S_oeis_a271228
