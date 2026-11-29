import Mathlib

/-!
# OEIS A398603: least end of an n-term arithmetic progression of sums of two squares

Source: https://oeis.org/A398603
Credit: Sudharsan Rajendiran

A398603(n) (offset 1) is the least number which is the end (largest term) of an arithmetic
progression of `n` numbers that are sums of two squares (A001481, squares of `0` allowed). A093365(n)
is the same with sums of two nonzero squares (A000404). Hugo Pfoertner conjectured (Aug 2026) that
`A398603(n) = A093365(n)` for `n ≥ 13`; this is the statement formalized here.

Conventions: `IsAP S n L d` says that `L, L - d, ..., L - (n - 1) d` are all natural numbers
(`i * d ≤ L`) satisfying `S`; the step `d` is positive. `a n` and `b n` are the least `L` for which
such a `d` exists, with `S` the property of being `x^2 + y^2` with `x, y : ℕ` (for `a`) or with
`x, y ≥ 1` (for `b`). For `n = 1` this gives `a 1 = 0` and `b 1 = 2`, as in the data. The definitions
reproduce the first 21 listed terms of both sequences (checked numerically).
-/

namespace OMA.S_oeis_a398603

/-- `m` is a sum of two squares (A001481). -/
def SumTwoSq (m : ℕ) : Prop := ∃ x y : ℕ, m = x ^ 2 + y ^ 2

/-- `m` is a sum of two nonzero squares (A000404). -/
def SumTwoPosSq (m : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ m = x ^ 2 + y ^ 2

/-- `L, L - d, ..., L - (n - 1) d` are natural numbers satisfying `S`. -/
def IsAP (S : ℕ → Prop) (n L d : ℕ) : Prop := ∀ i < n, i * d ≤ L ∧ S (L - i * d)

/-- A398603(n): the least end of an `n`-term arithmetic progression of sums of two squares. -/
noncomputable def a (n : ℕ) : ℕ := sInf {L : ℕ | ∃ d : ℕ, 0 < d ∧ IsAP SumTwoSq n L d}

/-- A093365(n): the least end of an `n`-term arithmetic progression of sums of two nonzero
squares. -/
noncomputable def b (n : ℕ) : ℕ := sInf {L : ℕ | ∃ d : ℕ, 0 < d ∧ IsAP SumTwoPosSq n L d}

theorem main : ∀ n : ℕ, 13 ≤ n → a n = b n := by
  sorry

end OMA.S_oeis_a398603
