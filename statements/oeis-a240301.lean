import Mathlib

/-!
# OEIS A240301: Arithmetic progressions of primes (or 1) ending at prime(n)

Source: https://oeis.org/A240301
Credit: Sudharsan Rajendiran

A240301(n) (offset 2) is the number of sets of three positive integers `p_1 < p_2 < p_3` with
`2*p_2 = p_1 + p_3`, where each `p_i` is either 1 or a prime number, and `p_3 = prime(n)`.
The entry states the conjecture that every positive integer appears a positive finite number of
times in this sequence. We state this: for every `m >= 1`, the set of indices `n >= 2` with
`a(n) = m` is nonempty and finite.

Conventions: `prime(n)` is `Nat.nth Nat.Prime (n - 1)` (so `prime(1) = 2`); a set
`{p_1, p_2, p_3}` with `p_3 = prime(n)` fixed is counted as the pair `(p_1, p_2)` with
`1 <= p_1 < p_2 < prime(n)`.
-/

namespace OMA.S_oeis_a240301

/-- `x` is 1 or a prime. -/
def OneOrPrime (x : ℕ) : Prop := x = 1 ∨ x.Prime

instance : DecidablePred OneOrPrime := fun x => by unfold OneOrPrime; infer_instance

/-- The `n`-th prime, `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A240301(n): the number of pairs `p_1 < p_2 < prime(n)` of numbers that are 1 or prime with
`2*p_2 = p_1 + prime(n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (prime n) ×ˢ Finset.Ico 1 (prime n)).filter fun q =>
    q.1 < q.2 ∧ 2 * q.2 = q.1 + prime n ∧ OneOrPrime q.1 ∧ OneOrPrime q.2).card

theorem main : ∀ m : ℕ, 1 ≤ m →
    {n : ℕ | 2 ≤ n ∧ a n = m}.Nonempty ∧ {n : ℕ | 2 ≤ n ∧ a n = m}.Finite := by
  sorry

end OMA.S_oeis_a240301
