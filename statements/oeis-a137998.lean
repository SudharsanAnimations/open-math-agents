import Mathlib

/-!
# OEIS A137998: least k such that floor(16^n / 10^k) is 1, 2, 4 or 8 mod 10

Source: https://oeis.org/A137998
Credit: Sudharsan Rajendiran

A137998(n) (offset 1) is the least `k` such that `floor(16^n / 10^k) ≡ 1, 2, 4` or `8 (mod 10)`,
i.e. the position (counting the units digit as position 0) of the least significant decimal digit of
`16^n` lying in `{1, 2, 4, 8}`, or `0` if there is no such digit. The entry (M. F. Hasler, 2008)
remarks that it appears that `16^4 = 65536` is the only power of 2 containing none of the digits
`1, 2, 4, 8` (a strengthening of a conjecture of J. Shallit, see A071071).

We state this as a conjunction: (1) for `n ≥ 1`, `a n = 0` iff `n = 4`; (2) for every `m : ℕ`, the
decimal expansion of `2^m` has no digit in `{1, 2, 4, 8}` iff `m = 16`.

Conventions: `floor(16^n / 10^k)` is natural-number division `16 ^ n / 10 ^ k`; decimal digits are
`Nat.digits 10`. Since `16^n` ends in `6`, the value `k = 0` never occurs as a genuine position,
so the value `0` unambiguously means that no such digit exists.
-/

namespace OMA.S_oeis_a137998

/-- The digit set `{1, 2, 4, 8}`. -/
def good : Finset ℕ := {1, 2, 4, 8}

open Classical in
/-- A137998(n): the least `k` with `(16^n / 10^k) % 10 ∈ {1, 2, 4, 8}`, or `0` if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ k, (16 ^ n / 10 ^ k) % 10 ∈ good then Nat.find h else 0

theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ n = 4)) ∧
      (∀ m : ℕ, (∀ d ∈ Nat.digits 10 (2 ^ m), d ∉ good) ↔ m = 16) := by
  sorry

end OMA.S_oeis_a137998
