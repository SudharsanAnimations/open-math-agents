import Mathlib

/-!
# OEIS A307706: unitary divisors of n smaller than sqrt((sqrt 2 - 1) n)

Source: https://oeis.org/A307706
Credit: Sudharsan Rajendiran

A307706(n) (offset 1) is the number of unitary divisors `d` of `n` (`d ∣ n` and
`gcd(d, n/d) = 1`) with `d < sqrt((sqrt 2 - 1) n)`. The entry relates it to A024359(n), the number of
primitive Pythagorean triangles with short leg `n`, and to A132404(k), the smallest short leg of exactly
`k` primitive Pythagorean triangles (0 if none). Jianing Song (Apr 2019) notes that for `k ≥ 2` the
earliest occurrence of `k` in A307706 is at `n = A132404(k)/2` if A132404(k) is even (and thus a
multiple of 4), and conjectures that this is always the case.

Reading chosen: for every `k ≥ 2` that occurs as a value of A024359 (i.e. A132404(k) ≠ 0), the least
short leg `A` of exactly `k` primitive Pythagorean triangles is divisible by 4, and the earliest
occurrence of `k` in A307706 is at `n = A / 2`.

Conventions: a primitive Pythagorean triangle is given by coprime `u > v ≥ 1` with `u - v` odd, legs
`2uv` and `u^2 - v^2`; its short leg is the minimum of the two (all such parameters with short leg `n`
satisfy `u ≤ n`, so the count ranges over `1 ≤ v < u ≤ n`). The real bound `d < sqrt((sqrt 2 - 1) n)` is
written equivalently as `d^2 < (sqrt 2 - 1) n` over `ℝ`.
-/

namespace OMA.S_oeis_a307706

open Classical in
/-- A307706(n): the number of unitary divisors `d` of `n` with `d^2 < (sqrt 2 - 1) n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun d : ℕ =>
    d ∣ n ∧ Nat.gcd d (n / d) = 1 ∧ ((d : ℝ) ^ 2 < (Real.sqrt 2 - 1) * (n : ℝ)))).card

/-- A024359(n): the number of primitive Pythagorean triangles with short leg `n`, counted by their
parameters `(u, v)` with `1 ≤ v < u`, `gcd(u, v) = 1`, `u - v` odd and `min(2uv, u^2 - v^2) = n`. -/
def legs (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p : ℕ × ℕ =>
    p.2 < p.1 ∧ Nat.gcd p.1 p.2 = 1 ∧ Odd (p.1 - p.2) ∧
      min (2 * p.1 * p.2) (p.1 ^ 2 - p.2 ^ 2) = n)).card

theorem main :
    ∀ k : ℕ, 2 ≤ k → ∀ A : ℕ, 1 ≤ A → legs A = k → (∀ B : ℕ, 1 ≤ B → B < A → legs B ≠ k) →
      4 ∣ A ∧ a (A / 2) = k ∧ ∀ m : ℕ, 1 ≤ m → m < A / 2 → a m ≠ k := by
  sorry

end OMA.S_oeis_a307706
