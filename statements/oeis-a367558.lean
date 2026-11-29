import Mathlib

/-!
# OEIS A367558: knight paths between opposite corners lowering Manhattan distance

Source: https://oeis.org/A367558
Credit: Sudharsan Rajendiran

A367558(n) is the number of knight paths from opposite corners of an `n X n` matrix, using only
turns that lower the Manhattan distance (offset 0). Vaclav Kotesovec conjectured (Nov 28 2023)
that `a(n+1)/a(n)` tends to `d = 5.566315770083119...`, the real root of
`d^3 - 4d^2 - 8d - 4 = 0`. We state this limit for (every, in fact the unique) real root `d`.

Conventions: we use the formula of the entry, `a(0) = 0` and `a(n+1) = F(n,n,n)`, where
`F(a,b,n) = 1` if `a = b = 0`, `F(a,b,n) = 0` if `a < 0`, `b < 0`, `a > n` or `b > n`, and
otherwise `F(a,b,n) = F(a-1,b-2,n) + F(a-2,b-1,n) + F(a+1,b-2,n) + F(a-2,b+1,n)`. Each step lowers
`a + b` by at least 1, so we evaluate `F` with a fuel argument `t` (returning 0 when the fuel runs
out away from the origin); fuel `2n` is enough to make `F n (2n) n n` equal to `F(n,n,n)`.
The ratio is taken in ℝ (with `x / 0 = 0`, irrelevant in the limit since `a(n) > 0` for `n ≥ 4`).
-/

namespace OMA.S_oeis_a367558

/-- The counting function `F(a,b,n)` of the entry, with fuel `t`. -/
def F (n : ℕ) : ℕ → ℤ → ℤ → ℕ
  | 0, a, b => if a = 0 ∧ b = 0 then 1 else 0
  | t + 1, a, b =>
    if a = 0 ∧ b = 0 then 1
    else if a < 0 ∨ b < 0 ∨ (n : ℤ) < a ∨ (n : ℤ) < b then 0
    else F n t (a - 1) (b - 2) + F n t (a - 2) (b - 1) + F n t (a + 1) (b - 2) +
      F n t (a - 2) (b + 1)

/-- A367558(n): `a(0) = 0`, `a(n+1) = F(n,n,n)`. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => F n (2 * n) n n

theorem main :
    ∀ d : ℝ, d ^ 3 - 4 * d ^ 2 - 8 * d - 4 = 0 →
      Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a367558
