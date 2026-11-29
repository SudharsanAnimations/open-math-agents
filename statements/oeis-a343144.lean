import Mathlib

/-!
# OEIS A343144: smallest m with n divisors such that m + 1 has n + 1 divisors

Source: https://oeis.org/A343144
Credit: Sudharsan Rajendiran

A343144(n) is the smallest number `m` with `n` divisors such that `m + 1` has `n + 1` divisors, or
`0` if no such number exists. Jon E. Schoenfield conjectured (Apr 2021) that `a(n) = 0` for more
than 95% of the indices `n` in `1..1000`. We state: the number of `n` with `1 ≤ n ≤ 1000` for which
no `m` with `τ(m) = n` and `τ(m + 1) = n + 1` exists is greater than `950`.

Conventions: `τ(m) = (Nat.divisors m).card`; `a(n) = 0` exactly when no such `m` exists
(`m = 0` never qualifies since `Nat.divisors 0 = ∅` and `n ≥ 1`).
-/

namespace OMA.S_oeis_a343144

/-- `n` is an index with `a(n) = 0`: no `m` has `n` divisors with `m + 1` having `n + 1` divisors. -/
def IsZeroIndex (n : ℕ) : Prop :=
  ¬ ∃ m : ℕ, (Nat.divisors m).card = n ∧ (Nat.divisors (m + 1)).card = n + 1

theorem main : 950 < Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ 1000 ∧ IsZeroIndex n} := by
  sorry

end OMA.S_oeis_a343144
