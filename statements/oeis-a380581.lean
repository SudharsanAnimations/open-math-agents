import Mathlib

/-!
# OEIS A380581: [x^n] G(x)^n for G(x) = Product_{k >= 1} 1/(1 - x^k)^(k^4)

Source: https://oeis.org/A380581
Credit: Sudharsan Rajendiran

A380581: `a(n) = [x^n] G(x)^n`, where `G(x) = Product_{k >= 1} 1/(1 - x^k)^(k^4)` is the g.f. of
A023873 (offset 0). Peter Bala conjectures: `a(p) = 1 (mod p^3)` for all primes `p >= 5`; more
generally the supercongruence `a(n p^r) = a(n p^(r-1)) (mod p^(3r))` holds for all primes `p >= 5`
and positive integers `n` and `r`; and for integers `A >= 1` and `B`, the sequence
`u(n) = [x^(A n)] G(x)^(B n)` (the case `A = B = 1` being the present sequence) satisfies the same
supercongruences. We state all three claims as a conjunction (for `u`, the supercongruence
`u(n p^r) = u(n p^(r-1)) (mod p^(3r))`).

Conventions: we work in `PowerSeries ℚ`. Every factor with `k > N` is `1 + O(x^(N+1))`, so for
coefficients up to `x^N` we may use the finite product `Gt N` over `1 <= k <= N`; we take
`N = A n` for `u` (and `N = n` for `a`). For `B < 0`, `G(x)^(B n)` is `(G(x)⁻¹)^(|B| n)`. Values are
integers; the congruences are stated as `∃ z : ℤ, difference = p^e z` in `ℚ`.
-/

namespace OMA.S_oeis_a380581

open PowerSeries in
/-- The finite product `Prod_{k=1..N} 1/(1 - x^k)^(k^4)`, agreeing with `G` up to `x^N`. -/
noncomputable def Gt (N : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ Finset.Icc 1 N, ((1 - X ^ k)⁻¹) ^ (k ^ 4)

/-- A380581(n) = `[x^n] G(x)^n`. -/
noncomputable def a (n : ℕ) : ℚ := PowerSeries.coeff n (Gt n ^ n)

/-- `u(n) = [x^(A n)] G(x)^(B n)` for `A ≥ 1`, `B ∈ ℤ`. -/
noncomputable def u (A : ℕ) (B : ℤ) (n : ℕ) : ℚ :=
  PowerSeries.coeff (A * n)
    (if 0 ≤ B then Gt (A * n) ^ (B.toNat * n) else (Gt (A * n))⁻¹ ^ ((-B).toNat * n))

theorem main :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∃ z : ℤ, a p - 1 = ((p : ℚ) ^ 3) * (z : ℚ)) ∧
    (∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
      ∃ z : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = ((p : ℚ) ^ (3 * r)) * (z : ℚ)) ∧
    (∀ (A : ℕ) (B : ℤ) (p n r : ℕ), 1 ≤ A → p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
      ∃ z : ℤ, u A B (n * p ^ r) - u A B (n * p ^ (r - 1)) = ((p : ℚ) ^ (3 * r)) * (z : ℚ)) := by
  sorry

end OMA.S_oeis_a380581
