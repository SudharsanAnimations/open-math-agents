import Mathlib

/-!
# A system of complex equations forcing vanishing elementary symmetric polynomials

Source: https://mathoverflow.net/questions/234062
Credit: Sudharsan Rajendiran

The asker (MathOverflow question 234062) asks to prove: if complex numbers a_1, ..., a_N satisfy,
for every k = 1, ..., N-1,
  sum over j of sum over q = 0 .. N-1-k of C(N-1, q) C(N-1, k+q) |a_j|^(2N-2k-2q-2) a_j^k = 0,
then e_1(a) = ... = e_(N-1)(a) = 0, where e_k is the k-th elementary symmetric polynomial.
The asker reports checking N = 3 and N = 4 and believes it is true in general; the only answer
shows the purely algebraic analogue (treating conj a_j as independent variables) fails, but does
not settle the stated version with genuine absolute values.

Conventions: the a_j are indexed by Fin N; the inner sum over q = 0 .. N-1-k is
Finset.range (N - k); |a_j| is the complex norm, cast to ℂ; e_k(a) is the sum over k-element
subsets t of Fin N of the product of a_i over i in t.
-/

namespace OMA.S_mo_234062

/-- The k-th left-hand side of the system for a : Fin N → ℂ. -/
noncomputable def lhs (N : ℕ) (a : Fin N → ℂ) (k : ℕ) : ℂ :=
  ∑ j : Fin N, ∑ q ∈ Finset.range (N - k),
    ((N - 1).choose q : ℂ) * ((N - 1).choose (k + q) : ℂ) *
      ((‖a j‖ : ℝ) : ℂ) ^ (2 * N - 2 * k - 2 * q - 2) * a j ^ k

/-- The k-th elementary symmetric polynomial evaluated at a_1, ..., a_N. -/
def esym (N : ℕ) (a : Fin N → ℂ) (k : ℕ) : ℂ :=
  ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ i ∈ t, a i

theorem main :
    ∀ (N : ℕ) (a : Fin N → ℂ),
      (∀ k ∈ Finset.Icc 1 (N - 1), lhs N a k = 0) →
        ∀ k ∈ Finset.Icc 1 (N - 1), esym N a k = 0 := by
  sorry

end OMA.S_mo_234062
