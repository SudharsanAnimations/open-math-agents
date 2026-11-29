import Mathlib

/-!
# OEIS A077361: smallest prime whose external digits and internal digits both form primes

Source: https://oeis.org/A077361
Credit: Sudharsan Rajendiran

A077361 is described as the smallest n-digit prime whose external digits (the first and the last
digit, read as a two-digit number) as well as its internal digits (all digits except the first and
the last, read as a number, leading zeros allowed) form a prime, or `0` if no such number exists.
The entry conjectures that no entry is zero for `n > 2`.

Conventions: the entry has offset 0 and data `0, 0, 127, 1021, 10037, ...`, and its Mathematica
program computes `a(n)` as the smallest such prime with `n + 1` digits (for `n >= 2`), so the data
index `n` is the number of digits minus one. We follow the data and the program: `a n` is the least
prime `p` with `10^n <= p < 10^(n+1)` satisfying the digit condition, or `0` if there is none
(`a 0 = a 1 = 0` hold since there are no internal digits there to form a prime). We state the
conjecture literally: `a n ≠ 0` for all `n > 2`.

Digits: `Nat.digits 10 p` is little-endian, so its head is the last digit and its last entry is the
first digit; the internal digits are `(Nat.digits 10 p).tail.dropLast`, whose value (with leading
zeros) is `Nat.ofDigits 10` of that list.
-/

namespace OMA.S_oeis_a077361

/-- The external digits (first and last) of `p` form a prime, and so do its internal digits. -/
def Good (p : ℕ) : Prop :=
  (10 * (Nat.digits 10 p).getLastD 0 + (Nat.digits 10 p).headD 0).Prime ∧
    (Nat.ofDigits 10 (Nat.digits 10 p).tail.dropLast).Prime

open Classical in
/-- A077361(n): the least prime `p` with `n + 1` decimal digits and `Good p`, or `0` if none. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ p, 10 ^ n ≤ p ∧ p < 10 ^ (n + 1) ∧ p.Prime ∧ Good p then Nat.find h else 0

theorem main : ∀ n : ℕ, 2 < n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a077361
