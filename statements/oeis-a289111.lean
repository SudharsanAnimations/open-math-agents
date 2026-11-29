import Mathlib

/-!
# OEIS A289111: a(n) = (2^49 - 2)*n/3 + 444813635231

Source: https://oeis.org/A289111
Credit: Sudharsan Rajendiran

A289111(n) = `(2^49 - 2) * n / 3 + 444813635231`; the numbers `a(n)` and `a(n) + 2` form pairs of
consecutive Riesel numbers. The OEIS entry states the conjecture that `a(0) + 1 = 444813635232` is
the smallest nonnegative even number `m` such that for all `k ≥ 1` the absolute values of the numbers
`m - 2^k + 1` and `m - 2^k - 1` are composite. We state this as `IsLeast` of the set of such `m`
(so it includes that `444813635232` itself has the property).

Conventions: a natural number `x` is composite when `1 < x` and `x` is not prime; the differences are
computed in `ℤ` and their absolute values taken with `Int.natAbs`.
-/

namespace OMA.S_oeis_a289111

/-- `x` is composite: `x > 1` and `x` is not prime. -/
def IsComposite (x : ℕ) : Prop := 1 < x ∧ ¬ x.Prime

/-- `m` is even and `|m - 2^k + 1|`, `|m - 2^k - 1|` are composite for every `k ≥ 1`. -/
def Good (m : ℕ) : Prop :=
  Even m ∧ ∀ k : ℕ, 1 ≤ k →
    IsComposite ((m : ℤ) - 2 ^ k + 1).natAbs ∧ IsComposite ((m : ℤ) - 2 ^ k - 1).natAbs

theorem main : IsLeast {m : ℕ | Good m} 444813635232 := by
  sorry

end OMA.S_oeis_a289111
