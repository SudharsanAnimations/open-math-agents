import Mathlib

/-!
# Irreducibility of the polynomials x^n + (1 - x)^n + a^n for a rational a ∉ {0, ±1}

Source: https://arxiv.org/abs/2510.00020
Credit: Sudharsan Rajendiran

H. Karapetyan and R. Hambardzumyan, Irreducibility and locus of complex roots of polynomials
related to Fermat's Last Theorem (arXiv 2510.00020), study `K_{a,n}(x) = x^n + (1 - x)^n + a^n`
for `a ∈ ℚ` and integers `n > 1`. Question 1.2 asks: for a rational `a ∉ {0, ±1}`, are the
polynomials `K_{a,n}` irreducible over `ℚ`? (Verified by computer for `a = ± p/q`,
`0 < p, q < 200`, `n < 100`; proved for `v₂(a) = -1` and some other families.) We state the
affirmative answer, for every integer `n > 1`.

Conventions: `K_{a,n}` is an element of `ℚ[X]`, the constant `a^n` being `C (a ^ n)`;
irreducibility is Mathlib's `Irreducible` in `Polynomial ℚ`.
-/

namespace OMA.S_arxiv_2510_00020

open Polynomial

/-- The polynomial `K_{a,n}(x) = x^n + (1 - x)^n + a^n` over `ℚ`. -/
noncomputable def K (a : ℚ) (n : ℕ) : ℚ[X] :=
  X ^ n + (1 - X) ^ n + C (a ^ n)

theorem main :
    ∀ (a : ℚ) (n : ℕ), a ≠ 0 → a ≠ 1 → a ≠ -1 → 1 < n → Irreducible (K a n) := by
  sorry

end OMA.S_arxiv_2510_00020
