import Mathlib

/-!
# OEIS A376336: least m with n dividing Ramanujan's tau(m)

Source: https://oeis.org/A376336
Credit: Sudharsan Rajendiran

A376336(n) is the least positive integer `m` such that `τ(m)` is divisible by `n`, where `τ` is
the Ramanujan tau function A000594, defined by `Sum_{m ≥ 1} τ(m) q^m = q Prod_{k ≥ 1} (1 - q^k)^24`.
The entry conjectures that `a(n)` exists for every positive integer `n`, and moreover
`a(n) ≤ n^2` for all `n > 0`. We state the stronger form: for every `n ≥ 1` there is `m` with
`1 ≤ m ≤ n^2` and `n ∣ τ(m)` (this implies existence and the bound for the least such `m`).

Conventions: `τ(m)` is computed as the coefficient of `X^m` in `X Prod_{k=1..m} (1 - X^k)^24` over
`ℤ`; the factors with `k > m` do not affect this coefficient, so this equals the coefficient of
`q^m` in the infinite product.
-/

namespace OMA.S_oeis_a376336

open PowerSeries

/-- Ramanujan's tau function `τ(m)`. -/
noncomputable def ramanujanTau (m : ℕ) : ℤ :=
  PowerSeries.coeff m (X * ∏ k ∈ Finset.Icc 1 m, (1 - X ^ k) ^ 24 : ℤ⟦X⟧)

theorem main : ∀ n ≥ 1, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ ramanujanTau m := by
  sorry

end OMA.S_oeis_a376336
