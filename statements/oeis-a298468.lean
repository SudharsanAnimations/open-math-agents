import Mathlib

/-!
# OEIS A298468: a system of 3 complementary equations

Source: https://oeis.org/A298468
Credit: Sudharsan Rajendiran

A298468 is the solution `(aa(n))` of the following system (Clark Kimberling): starting with
`aa(0) = 1`, `bb(0) = 2`, `cc(0) = 3`, for `n >= 1`: `aa(n)` = least new; `bb(n) = aa(n) + cc(n-1)`;
`cc(n)` = least new; where least new means the least positive integer not yet placed (offset 0).
N. J. A. Sloane conjectures (Nov 2019): for `t >= 1`, `aa(2t) = 5t + 1` (plus 1 if the binary
expansion of `t` ends in an odd number of 0's), and for `t >= 0`, `aa(2t+1) = 5t + 4`. We state
both parts as a conjunction.

Conventions: `st n = (aa(n), cc(n), S)` where `S` is the finite set of all numbers placed so far
(`aa(k)`, `bb(k)`, `cc(k)` for `k <= n`); the values are placed in the order `aa(n)`, `bb(n)`,
`cc(n)`, so `cc(n)` avoids `bb(n)`. Least new is an `sInf` over the complement of a finite set.
The binary expansion of `t >= 1` ends in exactly `padicValNat 2 t` zeros.
-/

namespace OMA.S_oeis_a298468

/-- The least positive integer not in `S`. -/
noncomputable def leastNew (S : Finset ℕ) : ℕ := sInf {k | 0 < k ∧ k ∉ S}

/-- `st n = (aa(n), cc(n), placed numbers)`. -/
noncomputable def st : ℕ → ℕ × ℕ × Finset ℕ
  | 0 => (1, 3, {1, 2, 3})
  | n + 1 =>
    let s := st n
    let a := leastNew s.2.2
    let S1 := insert (a + s.2.1) (insert a s.2.2)
    let c := leastNew S1
    (a, c, insert c S1)

/-- A298468(n) = `aa(n)`. -/
noncomputable def aa (n : ℕ) : ℕ := (st n).1

theorem main :
    (∀ t : ℕ, 1 ≤ t →
      aa (2 * t) = 5 * t + 1 + (if Odd (padicValNat 2 t) then 1 else 0)) ∧
    (∀ t : ℕ, aa (2 * t + 1) = 5 * t + 4) := by
  sorry

end OMA.S_oeis_a298468
