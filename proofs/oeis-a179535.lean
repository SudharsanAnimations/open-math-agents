import OMAStatements.S_oeis_a179535
import Mathlib

/-! Disproof for OEIS A179535: part (3) fails at the odd prime p = 3, where (-10/3) = (2/3) = -1 but
a(0) + a(1) + a(2) = 1 + 1 + 325 = 327, which is 3 modulo 9, not 0.
Credit: Sudharsan Rajendiran -/

namespace OMA.P179535
open OMA.S_oeis_a179535

theorem jac : jacobiSym (-10) 3 = -1 := by
  norm_num

theorem not_cong : ¬ ((∑ k ∈ Finset.range 3, (a k : ℤ)) ≡ 0 [ZMOD ((3 : ℕ) : ℤ) ^ 2]) := by
  simp [Finset.sum_range_succ, a, Int.ModEq]

end OMA.P179535

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a179535.main) := by
  intro h
  exact OMA.P179535.not_cong (h.2.2.1 3 Nat.prime_three (by norm_num) OMA.P179535.jac)
