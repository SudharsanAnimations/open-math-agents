import Mathlib

/-!
# OEIS A195307: where records occur in A129308

Source: https://oeis.org/A195307
Credit: Sudharsan Rajendiran

A129308(n) is the number of positive integers `k` such that `k * (k + 1)` divides `n` (the number
of oblong divisors of `n`). A195307 lists the positive integers `n` at which A129308 sets a new
record, i.e. `A129308(m) < A129308(n)` for every `1 ≤ m < n` (so `1` is the first term). The same
positions are the records of A195155 = 1 + A129308.

David A. Corneth conjectured (Apr 14 2021): for each term `k > 1` of the sequence there exists a
prime `p` such that `k / p` is in the sequence. We state this with `p ∣ k`, so that `k / p` is an
exact quotient.
-/

namespace OMA.S_oeis_a195307

/-- A129308(n): the number of positive integers `k` with `k * (k + 1)` dividing `n`
(for `n ≥ 1`, such `k` satisfy `k < n`). -/
def oblongDivCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => k * (k + 1) ∣ n)).card

/-- Membership in A195307: `n ≥ 1` and A129308 at `n` exceeds all earlier values. -/
def IsRecord (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → oblongDivCount m < oblongDivCount n

theorem main :
    ∀ k : ℕ, IsRecord k → 1 < k → ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ IsRecord (k / p) := by
  sorry

end OMA.S_oeis_a195307
