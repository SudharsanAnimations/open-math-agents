import Mathlib

/-!
# OEIS A229826: evil numbers divisible by 7 but not by 3

Source: https://oeis.org/A229826
Credit: Sudharsan Rajendiran

A229826 lists the evil numbers (A001969, an even number of 1's in binary) divisible by 7 but not
by 3. By the Moser-Newman phenomenon, among the first `N` positive multiples of 3 the evil numbers
are always in the majority. Vladimir Shevelev conjectured: if we remove the multiples of 3, then
among the first `N` such positive integers divisible by 7, the odious numbers (A000069, an odd
number of 1's in binary) are always in the majority. We state this conjecture.

Conventions: the binary weight of `m` is `(Nat.digits 2 m).sum`. The first `N` positive integers
divisible by 7 and not by 3 are exactly those `≤ x` for suitable `x`, and the counts only change at
such integers, so always in the majority is stated as: for every `x ≥ 7`, among the `m ≤ x` with
`7 ∣ m` and `¬ 3 ∣ m`, there are strictly more odious than evil numbers.
-/

namespace OMA.S_oeis_a229826

/-- The binary weight of `m`. -/
def wt (m : ℕ) : ℕ := (Nat.digits 2 m).sum

/-- The positive integers `≤ x` divisible by 7 but not by 3. -/
def cands (x : ℕ) : Finset ℕ := (Finset.Icc 1 x).filter fun m => 7 ∣ m ∧ ¬ 3 ∣ m

theorem main : ∀ x : ℕ, 7 ≤ x →
    ((cands x).filter fun m => Even (wt m)).card < ((cands x).filter fun m => Odd (wt m)).card := by
  sorry

end OMA.S_oeis_a229826
