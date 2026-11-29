import Mathlib

/-!
# OEIS A273216: first primes on Collatz trajectories of odd composites

Source: https://oeis.org/A273216
Credit: Sudharsan Rajendiran

A273216 lists, for the odd composite numbers `9, 15, 21, ...` in increasing order, the first prime
encountered by iterating the Collatz map `x -> x/2` (`x` even), `x -> 3x + 1` (`x` odd) from that
start. Bill McEachen (May 2016) conjectures that every prime number except `3` is encountered.

Conventions: `collatz` is the Collatz map on `ℕ`; a prime `p` is encountered from the odd composite
`m` (`m` odd, `1 < m`, not prime) if `collatz^[j] m = p` for some `j` with `collatz^[i] m` not prime
for all `i < j`. The claim: every prime `p ≠ 3` is encountered from some odd composite `m`.
-/

namespace OMA.S_oeis_a273216

/-- The Collatz map. -/
def collatz (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- `p` is the first prime on the Collatz trajectory of `m`. -/
def FirstPrime (m p : ℕ) : Prop :=
  ∃ j : ℕ, collatz^[j] m = p ∧ p.Prime ∧ ∀ i < j, ¬ (collatz^[i] m).Prime

theorem main : ∀ p : ℕ, p.Prime → p ≠ 3 →
    ∃ m : ℕ, Odd m ∧ 1 < m ∧ ¬ m.Prime ∧ FirstPrime m p := by
  sorry

end OMA.S_oeis_a273216
