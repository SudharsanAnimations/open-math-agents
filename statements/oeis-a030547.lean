import Mathlib

/-!
# OEIS A030547: steps of Reverse Then Add to reach a palindrome

Source: https://oeis.org/A030547
Credit: Sudharsan Rajendiran

A030547(n) is the number of terms (including the initial term) needed to reach a palindrome when
the Reverse Then Add map `x -> x + reverse(x)` is repeatedly applied to `n`, or -1 if a palindrome
is never reached (offset 1; data 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, ...). The entry states the
conjecture that `a(196)` is the smallest term equal to -1.

Conventions: a palindrome is a number whose base-10 digit list equals its reverse; `rev x` is
the number with the base-10 digits of `x` reversed. `a(n) = -1` means no iterate `rta^[k] n` is a
palindrome, so the conjecture says: no iterate of 196 is a palindrome, and for every `1 ≤ n < 196`
some iterate of `n` is a palindrome.
-/

namespace OMA.S_oeis_a030547

/-- `k` is a palindrome in base 10. -/
def Pal (k : ℕ) : Prop := Nat.digits 10 k = (Nat.digits 10 k).reverse

/-- The Reverse Then Add map. -/
def rta (x : ℕ) : ℕ := x + Nat.ofDigits 10 (Nat.digits 10 x).reverse

theorem main : (∀ k : ℕ, ¬ Pal (rta^[k] 196)) ∧
    ∀ n : ℕ, 1 ≤ n → n < 196 → ∃ k : ℕ, Pal (rta^[k] n) := by
  sorry

end OMA.S_oeis_a030547
