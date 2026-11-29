import Mathlib

/-!
# OEIS A395412: squarefree d < prime(n) with P(n)/d + d prime

Source: https://oeis.org/A395412
Credit: Sudharsan Rajendiran

A395412(n) is the number of integers k such that `A002110(n)/A005117(k) + A005117(k)` is prime,
where `A005117(k) < prime(n)`; that is, the number of squarefree `d` with `1 ≤ d < prime(n)` such that
`P(n)/d + d` is prime, where `P(n) = A002110(n)` is the n-th primorial (the product of the first
`n` primes). Alain Rocchelli conjectured (Apr 2026) that `a(n)` is never `0`. (A second, asymptotic
conjecture about average values is not stated here.)

Conventions: offset 1; `prime(n) = Nat.nth Nat.Prime (n - 1)`; `P(n) = ∏ i ∈ range n, prime(i + 1)`.
Every squarefree `d < prime(n)` divides `P(n)`, so `P(n) / d` is exact natural division.
-/

namespace OMA.S_oeis_a395412

/-- The n-th primorial A002110(n): the product of the first `n` primes. -/
noncomputable def primorial' (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- A395412(n): the number of squarefree `d` with `1 ≤ d < prime(n)` such that
`A002110(n)/d + d` is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.nth Nat.Prime (n - 1))).filter
    (fun d => Squarefree d ∧ (primorial' n / d + d).Prime)).card

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a395412
