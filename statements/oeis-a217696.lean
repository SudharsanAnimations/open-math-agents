import Mathlib

/-!
# OEIS A217696: least k with p the smallest prime 3 mod 4 such that 4k + 2 - p is prime

Source: https://oeis.org/A217696
Credit: Sudharsan Rajendiran

Let `p = A002145(n)` be the `n`-th prime of the form `4k + 3`. Then A217696(n) is the smallest
number `k` such that `p` is the smallest prime of the form `4k + 3` for which `4k + 2 - p` is
prime. The entry records the conjecture that `a(n)` is defined for all positive integers `n`, that
is: for every prime `p ≡ 3 (mod 4)` there is some `k` with `4k + 2 - p` prime and `4k + 2 - q` not
prime for every prime `q ≡ 3 (mod 4)` with `q < p`. We state this existence claim.

Conventions: natural-number subtraction; when `4k + 2 - p` is prime we have `p < 4k + 2`, so all
differences `4k + 2 - q` with `q < p` are honest (matching the PARI program of the entry).
-/

namespace OMA.S_oeis_a217696

/-- `p` is the smallest prime `≡ 3 (mod 4)` for which `4k + 2 - p` is prime. -/
def IsFirst (k p : ℕ) : Prop :=
  (4 * k + 2 - p).Prime ∧ ∀ q : ℕ, q.Prime → q % 4 = 3 → q < p → ¬ (4 * k + 2 - q).Prime

theorem main : ∀ p : ℕ, p.Prime → p % 4 = 3 → ∃ k : ℕ, IsFirst k p := by
  sorry

end OMA.S_oeis_a217696
