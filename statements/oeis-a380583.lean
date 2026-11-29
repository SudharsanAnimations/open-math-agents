import Mathlib

/-!
# OEIS A380583: a(n) = [x^n] G(x)^n with G(x) = Product_{k>=1} ((1 + x^(2k))/(1 - x^k))^(k^2)

Source: https://oeis.org/A380583
Credit: Sudharsan Rajendiran

A380583(n) = `[x^n] G(x)^n` (offset 0), where `G(x) = Product_{k >= 1} ((1 + x^(2k))/(1 - x^k))^(k^2)`.
Peter Bala conjectured (Jan 2025) that `a(p) ≡ 1 (mod p^3)` for all primes `p ≥ 7`, and more
generally that `a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 7` and positive
integers `n` and `r`. We state both. (A further conjectured generalization in the entry, to
sequences `u(n)` with parameters `A, B, C` and sign choices, is omitted: as printed its
definition of `u(n)` does not depend on `n` except through the coefficient index, so it is not
precise enough to state.)

Conventions: series are in `ℚ⟦X⟧`. The factor for `k` is `1 + x^k + (higher terms)`, so the
coefficient of `x^n` in `G(x)^n` only involves the factors with `k ≤ n`; we use the finite
product over `k ∈ [1, n]` (exact). The values are integers; a congruence `s ≡ t (mod N)` is
stated as `s - t = N z` for an integer `z`.
-/

namespace OMA.S_oeis_a380583

open PowerSeries in
/-- The partial product `Product_{k=1..M} ((1 + x^(2k))/(1 - x^k))^(k^2)`. -/
noncomputable def G (M : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ Finset.Icc 1 M, ((1 + X ^ (2 * k)) * (1 - X ^ k)⁻¹) ^ (k ^ 2)

/-- A380583(n) = `[x^n] G(x)^n`. -/
noncomputable def a (n : ℕ) : ℚ := PowerSeries.coeff n (G n ^ n)

theorem main :
    (∀ p : ℕ, p.Prime → 7 ≤ p → ∃ z : ℤ, a p - 1 = ((p : ℚ) ^ 3) * z) ∧
      (∀ p : ℕ, p.Prime → 7 ≤ p → ∀ n r : ℕ, 0 < n → 0 < r →
        ∃ z : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = ((p : ℚ) ^ (3 * r)) * z) := by
  sorry

end OMA.S_oeis_a380583
