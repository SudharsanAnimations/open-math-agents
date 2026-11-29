import Mathlib

/-!
# OEIS A364119: a(n) = 7*A364115(n) - 17*A364115(n-1)

Source: https://oeis.org/A364119
Credit: Sudharsan Rajendiran

A364119(n) (offset 1) is `7 * A364115(n) - 17 * A364115(n-1)`, where
`A364115(n) = [x^n] 1/(1 - x) * Legendre_P(n, (1 + x)/(1 - x))^4` (offset 0). The entry (Peter Bala)
conjectures, for all primes `p >= 7`:
1) `a(p) == a(1) (mod p^5)`;
2) for `r >= 2`, `a(p^r) == a(p^(r-1)) (mod p^(3r+3))`;
and that the same pair of supercongruences holds for the rational sequence
`b(n) = A364115(n)^63 / A364115(n-1)^17` (`n >= 1`). We state all four as a conjunction.

Conventions: we use `Legendre_P(n, y) = Sum_{k=0..n} C(n,k) C(n+k,k) ((y-1)/2)^k`; with
`y = (1+x)/(1-x)` one has `(y-1)/2 = x/(1-x)`, so `Legendre_P(n, (1+x)/(1-x))` is the power
series `Sum_{k=0..n} C(n,k) C(n+k,k) (x (1-x)^(-1))^k` over `ℚ`. Integer congruences are stated as
`∃ z : ℤ, difference = p^e * z`. For the rational sequence `b`, a congruence modulo `p^e` means
the difference is `p^e` times a `p`-integral rational: `∃ z w : ℤ, ¬ (p : ℤ) ∣ w ∧
difference = p^e * z / w`.
-/

namespace OMA.S_oeis_a364119

open PowerSeries in
/-- The power series `Legendre_P(n, (1 + x)/(1 - x))` over `ℚ`. -/
noncomputable def legP (n : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    (((n.choose k) * ((n + k).choose k) : ℕ) : PowerSeries ℚ) * (X * (1 - X)⁻¹) ^ k

open PowerSeries in
/-- A364115(n) = [x^n] 1/(1 - x) * Legendre_P(n, (1 + x)/(1 - x))^4. -/
noncomputable def u (n : ℕ) : ℚ := coeff n ((1 - X)⁻¹ * legP n ^ 4)

/-- A364119(n) = 7*A364115(n) - 17*A364115(n-1), for `n >= 1`. -/
noncomputable def a (n : ℕ) : ℚ := 7 * u n - 17 * u (n - 1)

/-- The multiplicative version `b(n) = A364115(n)^63 / A364115(n-1)^17`, for `n >= 1`. -/
noncomputable def b (n : ℕ) : ℚ := u n ^ 63 / u (n - 1) ^ 17

theorem main :
    ∀ p : ℕ, p.Prime → 7 ≤ p →
      (∃ z : ℤ, a p - a 1 = (p : ℚ) ^ 5 * z) ∧
      (∀ r : ℕ, 2 ≤ r → ∃ z : ℤ, a (p ^ r) - a (p ^ (r - 1)) = (p : ℚ) ^ (3 * r + 3) * z) ∧
      (∃ z w : ℤ, ¬ (p : ℤ) ∣ w ∧ b p - b 1 = (p : ℚ) ^ 5 * z / w) ∧
      (∀ r : ℕ, 2 ≤ r → ∃ z w : ℤ, ¬ (p : ℤ) ∣ w ∧
        b (p ^ r) - b (p ^ (r - 1)) = (p : ℚ) ^ (3 * r + 3) * z / w) := by
  sorry

end OMA.S_oeis_a364119
