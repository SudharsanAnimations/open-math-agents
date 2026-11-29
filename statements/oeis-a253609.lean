import Mathlib

/-!
# OEIS A253609: index of prime(k)^n in the Yellowstone permutation A098550

Source: https://oeis.org/A253609
Credit: Sudharsan Rajendiran

A253609 is the array `A(n, k)` = the index of `prime(k)^n` in the Yellowstone permutation
A098550. The entry conjectures: for all natural numbers `i, j, k`, `prime(k)^i` precedes
`prime(k)^(i+1)`, and `prime(k)^j` precedes `prime(k+1)^j`, in A098550.

Conventions: `Y` is A098550 with offset 1: `Y 1, Y 2, Y 3 = 1, 2, 3`, and each later entry is the
least number not yet in the sequence sharing a factor with the entry two places back and coprime
to the previous entry (built as a list, as in the approved A253573 statement). Primes are indexed
from 0: `Nat.nth Nat.Prime k` is `prime(k+1)`. Exponents range over `i, j ≥ 1` (for `j = 0` both
powers are `1`). `x` precedes `y` is stated as: there are indices `1 ≤ m < l` with `Y m = x` and
`Y l = y`.
-/

namespace OMA.S_oeis_a253609

/-- Next entry of the Yellowstone sequence given the list `L` of entries so far. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd (L.getLastD 0) m = 1 ∧
    1 < Nat.gcd (L.dropLast.getLastD 0) m}

/-- The first `k + 3` entries of A098550. -/
noncomputable def yList : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 => yList k ++ [next (yList k)]

/-- A098550(k), the Yellowstone permutation, offset 1. -/
noncomputable def Y (k : ℕ) : ℕ := (yList k).getD (k - 1) 0

/-- `x` precedes `y` in A098550. -/
def Precedes (x y : ℕ) : Prop := ∃ m l : ℕ, 1 ≤ m ∧ m < l ∧ Y m = x ∧ Y l = y

theorem main :
    (∀ i k : ℕ, 1 ≤ i →
      Precedes (Nat.nth Nat.Prime k ^ i) (Nat.nth Nat.Prime k ^ (i + 1))) ∧
    (∀ j k : ℕ, 1 ≤ j →
      Precedes (Nat.nth Nat.Prime k ^ j) (Nat.nth Nat.Prime (k + 1) ^ j)) := by
  sorry

end OMA.S_oeis_a253609
