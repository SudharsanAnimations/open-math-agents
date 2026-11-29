import Mathlib

/-!
# OEIS A298472: n and n-1 both nontrivial binomial coefficients

Source: https://oeis.org/A298472
Credit: Sudharsan Rajendiran

A298472 lists the numbers `n` such that `n` and `n - 1` are both nontrivial binomial coefficients,
where nontrivial means `binomial(r, s)` with `2 ≤ s ≤ r - 2`. Blokhuis et al. showed that the 20
listed values are complete up to `10^30`, and conjectured that there are no more. We state the
conjecture: `n` has this property if and only if it is one of the 20 listed values
`21, 36, 56, 253, 496, 561, 1771, 2926, 3655, 5985, 26335, 2895621, 2919736, 6471003, 21474181,
48792381, 346700278, 402073903, 1260501229261, 12864662659597529`.

Conventions: `2 ≤ s ≤ r - 2` is written `2 ≤ s ∧ s + 2 ≤ r` in `ℕ`; `n - 1` is natural subtraction
(for `n = 0` the property fails since `0` is not a binomial coefficient with `s ≤ r`).
-/

namespace OMA.S_oeis_a298472

/-- `m` is a nontrivial binomial coefficient `binomial(r, s)` with `2 ≤ s ≤ r - 2`. -/
def NontrivBinom (m : ℕ) : Prop := ∃ r s : ℕ, 2 ≤ s ∧ s + 2 ≤ r ∧ m = r.choose s

/-- The 20 known terms of A298472. -/
def known : Finset ℕ :=
  {21, 36, 56, 253, 496, 561, 1771, 2926, 3655, 5985, 26335, 2895621, 2919736, 6471003, 21474181,
    48792381, 346700278, 402073903, 1260501229261, 12864662659597529}

theorem main : ∀ n : ℕ, (NontrivBinom n ∧ NontrivBinom (n - 1)) ↔ n ∈ known := by
  sorry

end OMA.S_oeis_a298472
