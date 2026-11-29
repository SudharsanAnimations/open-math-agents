import Mathlib

/-!
# OEIS A076213: 2a(n) - 1 = sign(A005132(n+1) - A005132(n))

Source: https://oeis.org/A076213
Credit: Sudharsan Rajendiran

A076213(n) (offset 0) is `1` if Recamán's sequence A005132 increases from `n` to `n+1` and `0` if it
decreases (it never stays constant). Benoit Cloitre conjectured (Nov 2002) several properties of the
partial sums `s(n) = a(1) + ... + a(n)`; of these we state the precise one: `2 s(n) > n` for every
`n >= 1`. (The other claims are limits and asymptotics and are not included.)

Conventions: Recamán's sequence: `R(0) = 0`, and `R(n) = R(n-1) - n` if that is positive and not
already in the sequence, else `R(n) = R(n-1) + n`. `terms n` is the list `[R(n), ..., R(0)]`,
newest first. `a n = 1` if `R(n) < R(n+1)` and `0` otherwise.
-/

namespace OMA.S_oeis_a076213

/-- The list `[R(n), ..., R(0)]` of terms of Recamán's sequence A005132, newest first. -/
def terms : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let L := terms n
    let x := L.headD 0
    if n + 1 < x ∧ x - (n + 1) ∉ L then (x - (n + 1)) :: L else (x + (n + 1)) :: L

/-- Recamán's sequence A005132. -/
def recaman (n : ℕ) : ℕ := (terms n).headD 0

/-- A076213(n): `1` if `R(n) < R(n+1)`, else `0`. -/
def a (n : ℕ) : ℕ := if recaman n < recaman (n + 1) then 1 else 0

theorem main : ∀ n : ℕ, 1 ≤ n → n < 2 * ∑ k ∈ Finset.Icc 1 n, a k := by
  sorry

end OMA.S_oeis_a076213
