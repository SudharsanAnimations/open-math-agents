import Mathlib

/-!
# OEIS A338751: primes p with (p s) mod q and (p s) mod r a pair of twin primes

Source: https://oeis.org/A338751
Credit: Sudharsan Rajendiran

A338751 lists the primes `p` such that `(p*s) mod q` and `(p*s) mod r` are a pair of twin primes,
where `q, r, s` are the next three primes after `p` (terms 3, 37, 53, 563, 877, 1297, ...).
With gaps `g1 = q - p`, `g2 = r - q`, `g3 = s - r`, J. M. Bergot and Robert Israel (Nov 2020) remark
that, according to Cramér's conjecture, `g1*(g2+g3) < q` and `(g1+g2)*g3 < r` for all but finitely
many `p`, and that the only exception in this sequence appears to be `p = 3`. We state both claims
as a conjunction: (1) Cramér's conjecture implies that only finitely many primes `p` violate the two
inequalities; (2) every term `p ≠ 3` of the sequence satisfies both inequalities.

Conventions: `P k = Nat.nth Nat.Prime k` (so `P 0 = 2`); for `p = P k` we have `q = P (k+1)`,
`r = P (k+2)`, `s = P (k+3)`. A pair of twin primes means two primes differing by 2 (in either
order); for all listed terms this agrees with the Maple program's ordered test `r3 = r2 + 2`.
Finiteness is stated for the set of indices `k`. Cramér's conjecture is taken in the form
`P (n+1) - P n = O((log P n)^2)`.
-/

namespace OMA.S_oeis_a338751

/-- The `k`-th prime, `P 0 = 2`. -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- Cramér's conjecture: `P (n+1) - P n = O((log P n)^2)`. -/
def CramerConjecture : Prop :=
  Asymptotics.IsBigO Filter.atTop (fun n : ℕ => ((P (n + 1) : ℝ) - P n))
    (fun n : ℕ => Real.log (P n) ^ 2)

/-- `P k` belongs to A338751: `(p*s) mod q` and `(p*s) mod r` are primes differing by 2. -/
def InSeq (k : ℕ) : Prop :=
  (P k * P (k + 3) % P (k + 1)).Prime ∧ (P k * P (k + 3) % P (k + 2)).Prime ∧
    (P k * P (k + 3) % P (k + 1) + 2 = P k * P (k + 3) % P (k + 2) ∨
      P k * P (k + 3) % P (k + 2) + 2 = P k * P (k + 3) % P (k + 1))

/-- The two gap inequalities `g1*(g2+g3) < q` and `(g1+g2)*g3 < r` for `p = P k`. -/
def GapIneq (k : ℕ) : Prop :=
  (P (k + 1) - P k) * (P (k + 3) - P (k + 1)) < P (k + 1) ∧
    (P (k + 2) - P k) * (P (k + 3) - P (k + 2)) < P (k + 2)

theorem main :
    (CramerConjecture → Set.Finite {k : ℕ | ¬ GapIneq k}) ∧
      ∀ k : ℕ, InSeq k → P k ≠ 3 → GapIneq k := by
  sorry

end OMA.S_oeis_a338751
