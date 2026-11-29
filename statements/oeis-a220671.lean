import Mathlib

/-!
# OEIS A220671: generalized Melham conjecture for fifth powers of Chebyshev S polynomials

Source: https://oeis.org/A220671
Credit: Sudharsan Rajendiran

With Chebyshev's `S` polynomials (A049310), `S(-1, x) = 0`, `S(0, x) = 1`,
`S(n, x) = x S(n-1, x) - S(n-2, x)`, Wolfdieter Lang (Jan 2013) considers, for `m = 2`,
`H(2, n, x^2) := tau(0,x) tau(1,x) tau(2,x) * Sum_{k=0..n} (-1)^k (S(2k-1, x)/x)^5 / P(n, x^2)^2`,
where `tau(j, x) = 2 T(2j+1, x/2)/x` (so `tau(0) = 1`, `tau(1) = x^2 - 3`,
`tau(2) = x^4 - 5x^2 + 5`) and `P(n, x^2) = (1 - (-1)^n S(2n, x))/x^2`. The conjecture is that
`H(2, n, x^2)` is an integer polynomial of degree `3n` in `x^2`, for `n ≥ 1`; its coefficients form
row `n` of A220671. We state: for every `n ≥ 1`, `P(n)^2` divides the numerator in `ℤ[x]`, and the
quotient is an even polynomial (only even powers of `x`) of degree `6n` in `x`.

Conventions: the `k = 0` summand vanishes since `S(-1) = 0`, so the sum runs over `k = 1..n`.
`S(2k-1, x)` has zero constant term and `1 - (-1)^n S(2n, x)` is even with zero constant term, so
the divisions by `x` and `x^2` are exact; we write them with `Polynomial.divX`.
-/

namespace OMA.S_oeis_a220671

open Polynomial

/-- Chebyshev `S` polynomials: `S 0 = 1`, `S 1 = X`, `S (n + 2) = X * S (n + 1) - S n`. -/
noncomputable def S : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * S (n + 1) - S n

/-- `tau(0) tau(1) tau(2) = (x^2 - 3)(x^4 - 5x^2 + 5)`. -/
noncomputable def tauProd : ℤ[X] := (X ^ 2 - 3) * (X ^ 4 - 5 * X ^ 2 + 5)

/-- `P(n, x^2) = (1 - (-1)^n S(2n, x)) / x^2`. -/
noncomputable def P (n : ℕ) : ℤ[X] := divX (divX (1 - (-1) ^ n * S (2 * n)))

/-- The numerator `tauProd * Sum_{k=1..n} (-1)^k (S(2k-1, x)/x)^5`. -/
noncomputable def numer (n : ℕ) : ℤ[X] :=
  tauProd * ∑ k ∈ Finset.Icc 1 n, (-1) ^ k * (divX (S (2 * k - 1))) ^ 5

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ q : ℤ[X], numer n = P n ^ 2 * q ∧ q.natDegree = 6 * n ∧
      ∀ i : ℕ, Odd i → q.coeff i = 0 := by
  sorry

end OMA.S_oeis_a220671
