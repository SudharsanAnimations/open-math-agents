import Mathlib

/-!
# OEIS A254459: closed zebra paths on an unbounded chessboard

Source: https://oeis.org/A254459
Credit: Sudharsan Rajendiran

A254459(n) is the number of 2n-move closed zebra paths on an unbounded chessboard from a given
square back to the same square; the zebra is the leaper [2,3]. Vaclav Kotesovec conjectured (2015)
that the number of 2n-move closed paths of a leaper [r,s] with 0 < r < s and gcd(r,s) = 1 is
asymptotic to 2^(6n) / ((r^2+s^2) Pi n) when r + s is odd. We state the case of this sequence,
the zebra (r, s) = (2, 3), where r + s = 5 is odd and r^2 + s^2 = 13: a(n) ~ 64^n / (13 Pi n).

Conventions: a path of 2n moves is a word `w : Fin (2 * n) → ℤ × ℤ` of zebra moves (the eight
vectors (±2, ±3), (±3, ±2)); it is closed when the moves sum to zero. Asymptotic equivalence is
`Asymptotics.IsEquivalent Filter.atTop` over `n : ℕ`.
-/

namespace OMA.S_oeis_a254459

/-- The eight moves of the zebra, the leaper [2,3]. -/
def zebraMoves : Finset (ℤ × ℤ) :=
  {(2, 3), (2, -3), (-2, 3), (-2, -3), (3, 2), (3, -2), (-3, 2), (-3, -2)}

/-- A254459(n): the number of closed paths of 2n zebra moves. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin (2 * n) => zebraMoves).filter (fun w => ∑ i, w i = 0)).card

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (64 : ℝ) ^ n / (13 * Real.pi * n)) := by
  sorry

end OMA.S_oeis_a254459
