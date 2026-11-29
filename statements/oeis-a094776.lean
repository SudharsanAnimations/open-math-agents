import Mathlib

/-!
# OEIS A094776: Largest k such that 2^k does not contain the digit n

Source: https://oeis.org/A094776
Credit: Sudharsan Rajendiran

A094776(n) is the largest `k` such that the decimal representation of `2^k` does not contain the
digit `n`; offset 0, data `86, 91, 168, 153, 107, 71, 93, 71, 78, 108`. The entry notes that these
values are only conjectural (M. Taktikos, 2004). M. F. Hasler (Feb 2023) extended the definition to
every `n >= 0` (largest `k` such that the decimal string of `n` does not occur as a substring of the
decimal expansion of `2^k`) and conjectured the continuation `2000, 3020, 1942, 1465, 1859, 2507,
1950, 1849, 1850` for `n = 10, ..., 18`. We state all `19` conjectured values: for each
`n = 0..18`, the string of `n` does not occur in `2^(v n)`, but occurs in `2^k` for every `k > v n`.

Conventions: decimal strings are the little-endian digit lists `Nat.digits 10`; substring is
`List.IsInfix` (reversing both lists does not change infix-ness). For a single digit `n < 10` the
pattern is the one-element list `[n]` (so that `0` is the digit `0`, not the empty list).
-/

namespace OMA.S_oeis_a094776

/-- The decimal string of `n` as a little-endian digit list (`[n]` for a single digit). -/
def pat (n : ℕ) : List ℕ := if n < 10 then [n] else Nat.digits 10 n

/-- The decimal string of `n` occurs in the decimal expansion of `2^k`. -/
def Occurs (n k : ℕ) : Prop := pat n <:+: Nat.digits 10 (2 ^ k)

/-- The conjectured values `a(0), ..., a(18)`. -/
def v : List ℕ :=
  [86, 91, 168, 153, 107, 71, 93, 71, 78, 108, 2000, 3020, 1942, 1465, 1859, 2507, 1950, 1849, 1850]

theorem main : ∀ n : ℕ, n < 19 →
    ¬ Occurs n (v.getD n 0) ∧ ∀ k : ℕ, v.getD n 0 < k → Occurs n k := by
  sorry

end OMA.S_oeis_a094776
