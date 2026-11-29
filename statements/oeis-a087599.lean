import Mathlib

/-!
# OEIS A087599: every digit length has a triangular number with triangular digit-difference ghost

Source: https://oeis.org/A087599
Credit: Sudharsan Rajendiran

A087599(n) is the smallest nonzero `n`-digit term of A087597, or `0` if there is none. A087597 lists
the triangular numbers `m` such that A040115(m) is also triangular, where A040115(m) concatenates
the absolute values of the differences between adjacent decimal digits of `m` (leading zeros
omitted; A040115(m) = 0 for one-digit `m`). The entry conjectures that no term is zero, i.e. for
every `n ≥ 1` there is a nonzero `n`-digit triangular number `m` with A040115(m) triangular.

Conventions: triangular numbers are `k * (k + 1) / 2` for `k : ℕ` (so `0` is triangular). With the
little-endian digit list `L = Nat.digits 10 m`, the digits of A040115(m), little-endian, are
`|L[i] - L[i+1]|`, i.e. `List.zipWith` of `L` and `L.tail`; `Nat.ofDigits` then drops leading
zeros automatically. The number of decimal digits of `m > 0` is `(Nat.digits 10 m).length`.
-/

namespace OMA.S_oeis_a087599

/-- `t` is a triangular number. -/
def IsTri (t : ℕ) : Prop := ∃ k : ℕ, t = k * (k + 1) / 2

/-- A040115(m): concatenation of the absolute differences of adjacent decimal digits of `m`. -/
def ghost (m : ℕ) : ℕ :=
  Nat.ofDigits 10 (List.zipWith (fun x y : ℕ => ((x : ℤ) - y).natAbs)
    (Nat.digits 10 m) (Nat.digits 10 m).tail)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℕ, 0 < m ∧ (Nat.digits 10 m).length = n ∧ IsTri m ∧ IsTri (ghost m) := by
  sorry

end OMA.S_oeis_a087599
