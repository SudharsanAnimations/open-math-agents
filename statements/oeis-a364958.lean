import Mathlib

/-!
# OEIS A364958: fixed points of Sycamore's Doudna variant D(3)

Source: https://oeis.org/A364958
Credit: Sudharsan Rajendiran

A356867 is defined for `n ≥ 1` as follows: write `n = 3^m + k` with `3^m` the greatest power of 3
that is at most `n` (so `0 ≤ k < 3^(m+1) - 3^m`). If `k = 0` then `a(n) = n`; if `k > 0` then
`a(n)` is the smallest prime multiple `p * a(k)`, with `p ≠ 3` prime, that is not already a term
(i.e. not among `a(1), ..., a(n-1)`). A364958 lists the fixed points `n` with `a(n) = n`.
David James Sycamore conjectured (Aug 16 2023) that all terms are of the form `k * 3^e` with
`k ∈ {1, 2, 8, 91}` and `e ≥ 0`.

Conventions: `terms j` is the list `[a(1), ..., a(j)]`, built greedily; `Nat.log 3 n` is the exponent
`m` of the greatest power of 3 at most `n`. The value `a(n)` is `(terms n).getD (n - 1) 0`.
-/

namespace OMA.S_oeis_a364958

/-- The value of `a(n)` given the list `l = [a(1), ..., a(n-1)]` of earlier terms. -/
noncomputable def next (l : List ℕ) (n : ℕ) : ℕ :=
  if n - 3 ^ Nat.log 3 n = 0 then n
  else sInf {v | ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧
    v = p * l.getD (n - 3 ^ Nat.log 3 n - 1) 0 ∧ v ∉ l}

/-- `terms j = [a(1), ..., a(j)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | j + 1 => terms j ++ [next (terms j) (j + 1)]

/-- A356867(n), Sycamore's Doudna variant D(3), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- Conjecture: every fixed point `n ≥ 1` of A356867 (i.e. every term of A364958) has the form
`k * 3^e` with `k ∈ {1, 2, 8, 91}`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = n →
    ∃ k ∈ ({1, 2, 8, 91} : Finset ℕ), ∃ e : ℕ, n = k * 3 ^ e := by
  sorry

end OMA.S_oeis_a364958
