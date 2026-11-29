import Mathlib

/-!
# OEIS A107668: column 0 of the triangle A107667

Source: https://oeis.org/A107668
Credit: Sudharsan Rajendiran

A107667 is the lower triangular matrix `T` satisfying `T = D + SHIFT_LEFT(T^2)`, where
`SHIFT_LEFT` shifts each row one place to the left and `D` is the diagonal matrix `{1, 2, 3, ...}`;
A107668(n) = `T(n, 0)` (offset 0): `1, 4, 45, 816, 20225, ...`.
Mikhail Kurkov conjectured (Jun 2026) that `a(n) = (n+1) P(n+1, n+1)`, where
`P(n, k) = P(n-1, k) + n P(n, k-1)` for `1 < k < n`, with `P(n, 1) = 1` and `P(n, n) = n P(n, n-1)`.

Conventions: rows and columns of `T` are indexed from `0`. For a lower triangular `T`, the defining
equation says `T(n, n) = n + 1`, `T(n, k) = 0` for `k > n`, and for `k < n`
`T(n, k) = (T^2)(n, k+1) = ∑_{k < j ≤ n} T(n, j) T(j, k+1)`; this recursion (on `n - k`) is our
definition of `T`. The array `P(n, k)` is used only for `1 ≤ k ≤ n` (we set it to `0` elsewhere);
`P(n, 1) = 1` takes precedence, so `P(1, 1) = 1`.
-/

namespace OMA.S_oeis_a107668

/-- The triangle A107667: `T n k` is the entry in row `n`, column `k` of the lower triangular
matrix with `T = D + SHIFT_LEFT(T^2)`, `D = diag(1, 2, 3, ...)`. -/
def T (n k : ℕ) : ℕ :=
  if h : n ≤ k then (if n = k then n + 1 else 0)
  else ∑ j : Finset.Ioc k n, T n j * T j (k + 1)
termination_by n - k
decreasing_by
  all_goals
    have hj := Finset.mem_Ioc.mp j.2
    omega

/-- A107668(n) = `T(n, 0)`. -/
def a (n : ℕ) : ℕ := T n 0

/-- Kurkov's array: `P(n, 1) = 1`, `P(n, k) = P(n-1, k) + n P(n, k-1)` for `1 < k < n`,
`P(n, n) = n P(n, n-1)` for `n > 1`, and `0` outside `1 ≤ k ≤ n`. -/
def P : ℕ → ℕ → ℕ
  | _, 0 => 0
  | _, 1 => 1
  | 0, _ + 2 => 0
  | n + 1, k + 2 =>
    if k + 2 < n + 1 then P n (k + 2) + (n + 1) * P (n + 1) (k + 1)
    else if k + 2 = n + 1 then (n + 1) * P (n + 1) (k + 1) else 0

theorem main : ∀ n : ℕ, a n = (n + 1) * P (n + 1) (n + 1) := by
  sorry

end OMA.S_oeis_a107668
