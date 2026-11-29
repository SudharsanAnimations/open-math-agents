import Mathlib

/-!
# OEIS A095258: Smallest unused divisor of 2 + (sum of earlier terms)

Source: https://oeis.org/A095258
Credit: Sudharsan Rajendiran

A095258 (offset 1): `a(1) = 1`; `a(n+1)` is the smallest divisor of `2 + (a(1) + ... + a(n))` not
occurring earlier. It is conjectured (Reinhard Zumkeller) that the sequence is a permutation of the
positive integers (with inverse A095259). We state the permutation conjecture.

Conventions: the admissible set is always nonempty, because `2 + (a(1) + ... + a(n))` itself exceeds
every earlier term; the next term is taken as its `sInf`. `terms k` lists the first `k + 1` terms,
newest first, and `a n` is the `n`-th term for `n ≥ 1` (`a 0 = 0` is a placeholder). A permutation
of the positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a095258

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {d : ℕ | d ∣ l.sum + 2 ∧ d ∉ l}

/-- The first `k + 1` terms of A095258, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A095258(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a095258
