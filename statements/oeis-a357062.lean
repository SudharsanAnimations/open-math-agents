import Mathlib

/-!
# OEIS A357062: Solutions of n = x*y*z + x + y + z

Source: https://oeis.org/A357062
Credit: Sudharsan Rajendiran

A357062(n) is the number of ordered solutions `(x, y, z)` in positive integers of
`n = x*y*z + x + y + z` (offset 0). Conrey and Shah prove `a(n) << n^1.3 * log n * (log log n)^4`
and conjecture that `a(n) << n^e` for any `e > 0`. We state the conjecture: for every real
`e > 0`, `a(n) = O(n^e)` as `n → ∞`.

Conventions: any solution has `x, y, z ≤ n`, so we count triples in `[1, n]^3`.
-/

namespace OMA.S_oeis_a357062

/-- A357062(n): the number of ordered triples of positive integers `(x, y, z)` with
`x*y*z + x + y + z = n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun t => t.1 * t.2.1 * t.2.2 + t.1 + t.2.1 + t.2.2 = n)).card

/-- Conjecture (Conrey and Shah): `a(n) << n^e` for every `e > 0`. -/
theorem main :
    ∀ e : ℝ, 0 < e →
      Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ) ^ e) := by
  sorry

end OMA.S_oeis_a357062
