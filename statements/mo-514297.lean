import Mathlib

/-!
# MO 514297: positive integer solutions of x^4 + 3y^4 = z^4 + t^4

Source: https://mathoverflow.net/questions/514297
Credit: Sudharsan Rajendiran

The question asks whether there exist positive integers `x, y, z, t` with
`x^4 + 3 y^4 = z^4 + t^4`; it is described as the smallest diagonal homogeneous equation (by the
size measure `H = S * 2^d`) whose solvability in nonzero integers is open. We state the
existence of a positive integer solution.
-/

namespace OMA.S_mo_514297

theorem main :
    ∃ x y z t : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t ∧
      x ^ 4 + 3 * y ^ 4 = z ^ 4 + t ^ 4 := by
  sorry

end OMA.S_mo_514297
