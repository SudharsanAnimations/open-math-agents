import Mathlib

/-!
# An AKS-like primality criterion via the polynomials P_n^(a)

Source: https://mathoverflow.net/questions/287560
Credit: Sudharsan Rajendiran

Define `P_n^(a)(x) = ((x - √(x² + a))^n + (x + √(x² + a))^n) / 2`, equivalently by
`P_0 = 1`, `P_1 = x`, `P_{n+1} = 2x P_n + a P_{n-1}` (for `a = -1` these are the Chebyshev
polynomials `T_n`). The claim in the post: for `a ∈ ℤ`, `n ∈ ℕ`, `n ≥ 3` and `gcd(a, n) = 1`,
`n` is prime if and only if `P_n^(a)(x) ≡ x^n (mod n)`. We state this claim.

Conventions: `P_n^(a)` is defined in `Polynomial ℤ` by the recurrence. The congruence
`P_n^(a)(x) ≡ x^n (mod n)` is a congruence of polynomials (coefficientwise), stated as equality
after mapping the coefficients to `ZMod n`. `gcd(a, n) = 1` is `Int.gcd a n = 1`.
-/

namespace OMA.S_mo_287560

open Polynomial

/-- `P_n^(a)`: `P_0 = 1`, `P_1 = x`, `P_{n+2} = 2x P_{n+1} + a P_n`. -/
noncomputable def P (a : ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X
  | n + 2 => 2 * X * P a (n + 1) + C a * P a n

/-- For `n ≥ 3` and `gcd(a, n) = 1`: `n` is prime iff `P_n^(a)(x) ≡ x^n (mod n)`. -/
theorem main : ∀ (a : ℤ) (n : ℕ), 3 ≤ n → Int.gcd a n = 1 →
    (n.Prime ↔ (P a n).map (Int.castRingHom (ZMod n)) = X ^ n) := by
  sorry

end OMA.S_mo_287560
