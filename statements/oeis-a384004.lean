import Mathlib

/-!
# OEIS A384004: smallest k such that A010846(k) = n

Source: https://oeis.org/A384004
Credit: Sudharsan Rajendiran

A010846(k) is the number of `m` with `1 ≤ m ≤ k` such that every prime factor of `m` divides `k`
(equivalently, `m` divides some power of `k`). A384004(n), for `n ≥ 1`, is the smallest `k` with
A010846(k) = n. The OEIS entry conjectures that there are only 8 powerful terms (terms in A001694,
i.e. numbers `m` such that `p ∣ m` implies `p ^ 2 ∣ m` for every prime `p`; `1` is powerful).

We state this as: the set of indices `n ≥ 1` such that A384004(n) is powerful has exactly 8 elements
(using `Set.encard`, so the set is in particular finite). Since A010846(a(n)) = n, distinct indices
give distinct terms, so counting indices is the same as counting terms.

Conventions: `a n` is defined with `sInf`; it exists for every `n ≥ 1` since A010846(2^(n-1)) = n.
A010846(0) = 0, so `k = 0` is never a witness for `n ≥ 1`.
-/

namespace OMA.S_oeis_a384004

/-- A010846(k): the number of `m` in `1..k` all of whose prime factors divide `k`. -/
def A010846 (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter (fun m => m.primeFactors ⊆ k.primeFactors)).card

/-- A384004(n): the smallest `k` such that A010846(k) = n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | A010846 k = n}

/-- `m` is powerful (A001694): every prime dividing `m` divides it at least squared. -/
def IsPowerful (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

theorem main : {n : ℕ | 1 ≤ n ∧ IsPowerful (a n)}.encard = 8 := by
  sorry

end OMA.S_oeis_a384004
