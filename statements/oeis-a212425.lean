import Mathlib

/-!
# OEIS A212425: G.f. satisfies A(x) = (x + A(A(x)))^3

Source: https://oeis.org/A212425
Credit: Sudharsan Rajendiran

A212425 (offset 1): the g.f. `A(x) = Sum_{n>=1} a(n) x^(8n-5)` satisfies `A(x) = (x + A(A(x)))^3`.
The entry (Paul D. Hanna) conjectures that `(2n-1)` divides `a(n)` (see A212426), and more
generally: if `A(x) = (x + A(A(x)))^b`, where `A(x) = Sum_{n>=1} a(n) x^((b^2-1)(n-1)+b)`, then
`((b-1)(n-1)+1)` divides `a(n)`. We state both (the first is the case `b = 3`) as a conjunction,
the general one for every `b ≥ 2`.

Conventions: `A` is a formal power series over `ℚ` with zero constant term, taken as a hypothesis
together with the functional equation `A = (X + A(A(x)))^b`, where `A(A(x))` is
`PowerSeries.subst A A`. These hypotheses determine `A` uniquely: comparing orders, `A` has order
exactly `b`, and then the coefficient of `x^m` on the right side involves only coefficients of `A`
of index `< m`. The resulting coefficients are integers, and divisibility is stated in `ℚ` as:
the coefficient is `(divisor)` times an integer. (Checked numerically: the 10 first terms of
A212425 and the general claim for `b = 2, 4, 5` and `n ≤ 8`.)
-/

namespace OMA.S_oeis_a212425

/-- The defining conditions: zero constant term and `A = (x + A(A(x)))^b`. -/
def IsSol (b : ℕ) (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 0 ∧ A = (PowerSeries.X + PowerSeries.subst A A) ^ b

open PowerSeries in
theorem main :
    (∀ A : PowerSeries ℚ, IsSol 3 A → ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℤ, coeff (8 * n - 5) A = (2 * (n : ℚ) - 1) * m) ∧
    (∀ b : ℕ, 2 ≤ b → ∀ A : PowerSeries ℚ, IsSol b A → ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℤ, coeff ((b ^ 2 - 1) * (n - 1) + b) A = (((b - 1) * (n - 1) + 1 : ℕ) : ℚ) * m) := by
  sorry

end OMA.S_oeis_a212425
