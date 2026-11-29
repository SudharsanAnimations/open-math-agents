import Mathlib

/-!
# OEIS A186891: Stern polynomials of prime index are irreducible

Source: https://oeis.org/A186891
Credit: Sudharsan Rajendiran

A186891 lists the numbers `m` such that the Stern polynomial `B(m,x)` is irreducible. Maciej Ulas
and Oliwia Ulas conjecture that all primes are in this sequence, i.e. that `B(p,x)` is irreducible
for every prime `p`; this is what we state.

Conventions: the Stern polynomials are `B(0,x) = 0`, `B(1,x) = 1`, `B(2n,x) = x B(n,x)` and
`B(2n+1,x) = B(n,x) + B(n+1,x)`, as polynomials over `ℤ` (so `B(2,x) = x`, `B(3,x) = x + 1`,
`B(5,x) = 2x + 1`). Irreducibility is `Irreducible` in `ℤ[X]`; for odd `n` the constant term of
`B(n,x)` is 1, so `B(n,x)` is primitive and this agrees with irreducibility over `ℚ`.
-/

namespace OMA.S_oeis_a186891

open Polynomial in
/-- The Stern polynomial `B(n,x)`. -/
noncomputable def B : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if h : (n + 2) % 2 = 0 then X * B ((n + 2) / 2)
    else B ((n + 2) / 2) + B ((n + 2) / 2 + 1)
decreasing_by all_goals omega

theorem main : ∀ p : ℕ, p.Prime → Irreducible (B p) := by
  sorry

end OMA.S_oeis_a186891
