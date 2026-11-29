import Mathlib

/-!
# OEIS A295766: parity of the coefficients of an implicitly defined power series

Source: https://oeis.org/A295766
Credit: Sudharsan Rajendiran

A295766: the g.f. `A(x)` satisfies `[x^(n-1)] A(x)^(n^2)/n^2 = [x^(n-2)] A(x)^(n^2)` for `n >= 2`,
with `A'(0) = 1` (offset 0, `a(0) = 1`). The entry (Paul D. Hanna, Jan 2018) conjectures that `a(A075427(k) - 1)` is odd
and that `a(n)` is even elsewhere, where A075427 is `b(0) = 1`, `b(k) = b(k-1) + 1` for even `k`
and `b(k) = 2 b(k-1)` for odd `k`. We state: for every `n`, `a(n)` is an integer, and it is odd if
and only if `n + 1 = A075427(k)` for some `k`.

Conventions: `A` is taken as a hypothesis, a power series over `ℚ` with constant term 1 (the data
start with `a(0) = 1`) satisfying the coefficient conditions for all `n >= 2`. These conditions
determine `A` uniquely: in the condition for `n`, the coefficient `a(n-1)` enters
`[x^(n-1)] A(x)^(n^2)` linearly with factor `n^2` and all other terms involve only earlier
coefficients; the condition for `n = 2` gives `a(1) = 1 = A'(0)`. The integrality of the
coefficients is part of the statement (`∃ z : ℤ, coeff n A = z`), so that parity makes sense.
-/

namespace OMA.S_oeis_a295766

/-- A075427: `b 0 = 1`, `b k = b (k-1) + 1` for even `k`, `b k = 2 b (k-1)` for odd `k`. -/
def b : ℕ → ℕ
  | 0 => 1
  | k + 1 => if (k + 1) % 2 = 0 then b k + 1 else 2 * b k

theorem main : ∀ A : PowerSeries ℚ, PowerSeries.constantCoeff A = 1 →
    (∀ n : ℕ, 2 ≤ n →
      PowerSeries.coeff (n - 1) (A ^ (n ^ 2)) / ((n : ℚ) ^ 2) =
        PowerSeries.coeff (n - 2) (A ^ (n ^ 2))) →
    ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n A = (z : ℚ) ∧ (Odd z ↔ ∃ k : ℕ, n + 1 = b k) := by
  sorry

end OMA.S_oeis_a295766
