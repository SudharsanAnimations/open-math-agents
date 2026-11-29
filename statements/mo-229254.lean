import Mathlib

/-!
# Polynomials with some roots whose product is 1

Source: https://mathoverflow.net/questions/229254
Credit: Sudharsan Rajendiran

For a = (a_1, ..., a_{n-1}) consider the monic polynomial
x^n - (a_1 + C(n,1)) x^{n-1} + ... + (-1)^j (a_j + C(n,j)) x^{n-j} + ... + (-1)^n,
whose roots have product 1. The set of a for which k of its n roots (counted with
multiplicity) have product 1 is (the image of an irreducible variety, of dimension n - 2)
a hypersurface V(P) through the origin. The asker conjectures (My guess is that ...):
if k ≥ 2 and n - k ≥ 2 then P has no nonzero linear term, except in the case k = 2, n = 4.

Formalization conventions: the coordinate a_{i+1} is indexed by i : Fin (n - 1).
Since the Zariski closure of the locus is the irreducible hypersurface V(P), every polynomial
vanishing on the locus is a multiple of P, and P(0) = 0; hence P has zero linear term iff every
polynomial vanishing on the locus has all its degree-one coefficients equal to zero. We state
the conjecture in this second form.
-/

namespace OMA.S_mo_229254

/-- The polynomial x^n + Σ_{j=1}^{n-1} (-1)^j (a_j + C(n,j)) x^{n-j} + (-1)^n, with a_j = a (j-1). -/
noncomputable def poly (n : ℕ) (a : Fin (n - 1) → ℂ) : Polynomial ℂ :=
  Polynomial.X ^ n
    + ∑ i : Fin (n - 1),
        Polynomial.C ((-1 : ℂ) ^ ((i : ℕ) + 1) * (a i + (Nat.choose n ((i : ℕ) + 1) : ℂ)))
          * Polynomial.X ^ (n - ((i : ℕ) + 1))
    + Polynomial.C ((-1 : ℂ) ^ n)

/-- The locus of parameters for which some k roots (with multiplicity) have product 1. -/
def locus (n k : ℕ) : Set (Fin (n - 1) → ℂ) :=
  {a | ∃ t : Multiset ℂ, t ≤ (poly n a).roots ∧ Multiset.card t = k ∧ t.prod = 1}

theorem main :
    ∀ n k : ℕ, 2 ≤ k → 2 ≤ n - k → ¬ (n = 4 ∧ k = 2) →
      ∀ Q : MvPolynomial (Fin (n - 1)) ℂ,
        (∀ a ∈ locus n k, MvPolynomial.eval a Q = 0) →
          ∀ i : Fin (n - 1), MvPolynomial.coeff (Finsupp.single i 1) Q = 0 := by
  sorry

end OMA.S_mo_229254
