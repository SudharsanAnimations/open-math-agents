import Mathlib

/-!
# OEIS A356567: record runs of primes (2x-1)^2 + 2n

Source: https://oeis.org/A356567
Credit: Sudharsan Rajendiran

A354499(n) is the number of consecutive `x = 1, 2, 3, ...` for which `(2x - 1)^2 + 2n` is prime,
and A356567 lists the positions of its records (data 1, 2, 11, 29, 326; Amiram Eldar found no
further term below 10^8). The entry conjectures that this list is complete.

Conventions: `f n` (A354499) is the least `j` such that `(2j + 1)^2 + 2n` is not prime, i.e. the
number of leading odd squares `1, 9, 25, ...` giving primes. `n ≥ 1` is a record position when
`f m < f n` for every `1 ≤ m < n`. The conjecture: the record positions are exactly 1, 2, 11, 29, 326.
-/

namespace OMA.S_oeis_a356567

/-- A354499(n): the number of consecutive `x ≥ 1` with `(2x - 1)^2 + 2n` prime. -/
noncomputable def f (n : ℕ) : ℕ := sInf {j : ℕ | ¬ ((2 * j + 1) ^ 2 + 2 * n).Prime}

/-- `n` is a record position of `f` (a term of A356567). -/
def IsRecord (n : ℕ) : Prop := ∀ m : ℕ, 1 ≤ m → m < n → f m < f n

theorem main : ∀ n : ℕ, 1 ≤ n → (IsRecord n ↔ n ∈ ({1, 2, 11, 29, 326} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a356567
