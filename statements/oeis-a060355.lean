import Mathlib

/-!
# OEIS A060355: numbers k such that k and k+1 are powerful (no three consecutive powerful numbers)

Source: https://oeis.org/A060355
Credit: Sudharsan Rajendiran

A060355 lists the numbers `k` such that `k` and `k + 1` are powerful numbers: 8, 288, 675, 9800, ...
As quoted in the entry (Guy), Erdős conjectured in 1975 that there do not exist three consecutive
powerful integers; the first of a run of three consecutive powerful numbers (conjectured to be
empty) would lie in this sequence. We state Erdős' conjecture.

Conventions: `n` is powerful if `n ≥ 1` and `p^2 ∣ n` for every prime `p ∣ n` (so 1 is powerful).
The conjecture is that no `n ≥ 1` has `n`, `n + 1` and `n + 2` all powerful.
-/

namespace OMA.S_oeis_a060355

/-- `n` is a powerful number. -/
def Powerful (n : ℕ) : Prop := 1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

theorem main : ∀ n : ℕ, ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) := by
  sorry

end OMA.S_oeis_a060355
