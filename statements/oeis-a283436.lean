import Mathlib

/-!
# OEIS A283436: Hankel transform of A191529

Source: https://oeis.org/A283436
Credit: Sudharsan Rajendiran

A283436(n) is the Hankel transform of A191529, i.e. the determinant of the `(n+1) × (n+1)` matrix
`(b(i+j))_{0 ≤ i, j ≤ n}` (offset 0), where A191529(m) = b(m) is the number of dispersed Dyck paths of
length `m`: Motzkin paths of length `m` with no `(1,0)` steps at positive heights and with no initial
and no final `(1,0)` step. Colin Barker conjectured (Feb 2018) the recurrence
`a(n) = a(n-2) + a(n-3) - a(n-5) + a(n-6) - a(n-8) - a(n-9) + a(n-11)` for `n > 10` and the g.f.
`(1 + x - x^3 - 4x^4 - 4x^5 - 9x^6 - 5x^7 - 3x^8 - x^9 + x^10) / ((1 - x)^3 (1 + x)^2 (1 - x + x^2) (1 + x + x^2)^2)`.
We state both, the recurrence over `ℤ` and the g.f. as an identity of formal power series over `ℤ`
with the denominator multiplied across.

Conventions: a path of length `m` is a step vector `v : Fin m → ℤ` with entries in `{-1, 0, 1}`
(down, flat, up); its height after `i` steps is `ht v i`. It is a Motzkin path when all heights are
nonnegative and the final height is `0`; a flat step `v j = 0` must start at height `0`; for `m > 0`
the first and last steps are not flat. The empty path counts, so `b 0 = 1`.
-/

namespace OMA.S_oeis_a283436

/-- The height after the first `i` steps of the step vector `v`. -/
def ht {m : ℕ} (v : Fin m → ℤ) (i : ℕ) : ℤ :=
  ∑ j : Fin m, if j.val < i then v j else 0

/-- A191529(m): the number of dispersed Dyck paths of length `m` (Motzkin paths with no flat step
at positive height and no initial or final flat step). -/
noncomputable def b (m : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin m => Finset.Icc (-1 : ℤ) 1).filter (fun v =>
    (∀ i ≤ m, 0 ≤ ht v i) ∧ ht v m = 0 ∧
    (∀ j : Fin m, v j = 0 → ht v j.val = 0) ∧
    (∀ j : Fin m, (j.val = 0 ∨ j.val + 1 = m) → v j ≠ 0))).card

/-- A283436(n): the Hankel determinant `det (b(i+j))_{0 ≤ i, j ≤ n}`. -/
noncomputable def a (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin (n + 1) => (b (i.val + j.val) : ℤ)).det

open PowerSeries in
theorem main :
    (∀ n : ℕ, 10 < n → a n = a (n - 2) + a (n - 3) - a (n - 5) + a (n - 6) - a (n - 8)
        - a (n - 9) + a (n - 11)) ∧
    (PowerSeries.mk fun n => a n) *
        ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 2) =
      1 + X - X ^ 3 - 4 * X ^ 4 - 4 * X ^ 5 - 9 * X ^ 6 - 5 * X ^ 7 - 3 * X ^ 8 - X ^ 9 + X ^ 10 := by
  sorry

end OMA.S_oeis_a283436
