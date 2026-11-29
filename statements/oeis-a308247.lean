import Mathlib

/-!
# OEIS A308247: least integer not the difference of two prime(n)-smooth numbers

Source: https://oeis.org/A308247
Credit: Sudharsan Rajendiran

A308247(n), for `n ≥ 1`, is the least positive integer that is not the difference of two
`prime(n)`-smooth numbers. The known terms are 5, 41, 281, 1849, 9007, 35803. The entry conjectures
that the next terms are 158857, 681179, 2516509, 10772123, 51292187, 186323681 (if not, they would give
ABC-triples of quality greater than 2). We state that `a(7), ..., a(12)` take these values.

Conventions: `prime(n)` is `Nat.nth Nat.Prime (n - 1)`; a `prime(n)`-smooth number is a positive
integer all of whose prime factors are `≤ prime(n)`, i.e. an element of
`Nat.smoothNumbers (prime(n) + 1)`; `m` is such a difference if `x = y + m` for smooth `x, y`.
-/

namespace OMA.S_oeis_a308247

/-- `m` is the difference of two `q`-smooth numbers. -/
def IsSmoothDiff (q m : ℕ) : Prop :=
  ∃ x y : ℕ, x ∈ Nat.smoothNumbers (q + 1) ∧ y ∈ Nat.smoothNumbers (q + 1) ∧ x = y + m

/-- A308247(n) for `n ≥ 1`: the least positive integer that is not the difference of two
`prime(n)`-smooth numbers. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ IsSmoothDiff (Nat.nth Nat.Prime (n - 1)) m}

theorem main :
    a 7 = 158857 ∧ a 8 = 681179 ∧ a 9 = 2516509 ∧ a 10 = 10772123 ∧ a 11 = 51292187 ∧
      a 12 = 186323681 := by
  sorry

end OMA.S_oeis_a308247
