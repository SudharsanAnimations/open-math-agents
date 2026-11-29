import Mathlib

/-!
# OEIS A099617: denominators of the Taylor coefficients of sec(x) + tan(x)

Source: https://oeis.org/A099617
Credit: Sudharsan Rajendiran

A099617(n) is the denominator of the coefficient of `x^n` in the Taylor expansion of
`sec(x) + tan(x)` around `x = 0`. Petros Hadjicostas conjectured (Oct 2019; corrected by Jason
Yuen, Nov 2026) that for `n ≥ 0`, `a(n+1)/(n+1)` is the denominator of the `n`-th coefficient of the
Taylor expansion of `1/(1 + sin(x))` around `x = 0`. We state this.

Conventions: Taylor expansions are formal power series over `ℚ`, with `PowerSeries.sin ℚ` and
`PowerSeries.cos ℚ` the series of `sin` and `cos`; `sec(x) + tan(x) = (1 + sin x)/cos x`, and the
inverses are taken in `ℚ⟦X⟧` (constant terms 1). Denominators are `Rat.den` of the reduced
fractions; the identity `a(n+1)/(n+1) = den` is stated in `ℚ`.
-/

namespace OMA.S_oeis_a099617

open PowerSeries in
/-- The series of `sec(x) + tan(x) = (1 + sin x) / cos x`. -/
noncomputable def secTan : PowerSeries ℚ := (1 + sin ℚ) * (cos ℚ)⁻¹

open PowerSeries in
/-- The series of `1 / (1 + sin x)`. -/
noncomputable def invOnePlusSin : PowerSeries ℚ := (1 + sin ℚ)⁻¹

/-- A099617(n): the denominator of `[x^n] (sec x + tan x)`. -/
noncomputable def a (n : ℕ) : ℕ := (PowerSeries.coeff n secTan).den

theorem main :
    ∀ n : ℕ, (a (n + 1) : ℚ) / (n + 1) = ((PowerSeries.coeff n invOnePlusSin).den : ℚ) := by
  sorry

end OMA.S_oeis_a099617
