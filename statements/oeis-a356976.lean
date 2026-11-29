import Mathlib

/-!
# OEIS A356976: least modulus separating k^3 + 3k, k = 1..n

Source: https://oeis.org/A356976
Credit: Sudharsan Rajendiran

A356976(n) is the least positive integer `m` such that the numbers `k^3 + 3k` (`k = 1..n`) are
pairwise distinct modulo `m`. Zhi-Wei Sun formulated (Nov 16 2021) four conjectures:
1. for `n ≥ 15`, `a(n)` is the least power of 3 not smaller than `3n`;
2. for each `n ≥ 1`, the least `m` such that `2k^3 + k` (`k = 1..n`) are pairwise distinct modulo `m`
   is the least power of 2 not smaller than `n`;
3. for each `n ≥ 1`, the least such `m` for `2k^3 - 4k` is the least power of 3 not smaller than `n`;
4. for each `n ≥ 1` with `n ≠ 4`, the least such `m` for `16k^3 - 8k` is the least power of 3 not
   smaller than `n`.
We state all four as a conjunction.

Conventions: values are integers (`ℤ`), residues are `Int.emod`; pairwise distinct modulo `m` on
`k = 1..n` is `Set.InjOn` on `Set.Icc 1 n`. Least elements are `sInf` of the corresponding sets of
naturals (both sets are nonempty: a large `m` separates the finitely many values, and powers are
unbounded).
-/

namespace OMA.S_oeis_a356976

/-- The least `m ≥ 1` such that `f 1, ..., f n` are pairwise distinct modulo `m`. -/
noncomputable def leastMod (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ Set.InjOn (fun k => f k % (m : ℤ)) (Set.Icc 1 n)}

/-- The least power of `b` not smaller than `x`. -/
noncomputable def leastPow (b x : ℕ) : ℕ := sInf {q : ℕ | (∃ j : ℕ, q = b ^ j) ∧ x ≤ q}

/-- A356976(n). -/
noncomputable def a (n : ℕ) : ℕ := leastMod (fun k => (k : ℤ) ^ 3 + 3 * k) n

theorem main :
    (∀ n : ℕ, 15 ≤ n → a n = leastPow 3 (3 * n)) ∧
    (∀ n : ℕ, 1 ≤ n → leastMod (fun k => 2 * (k : ℤ) ^ 3 + k) n = leastPow 2 n) ∧
    (∀ n : ℕ, 1 ≤ n → leastMod (fun k => 2 * (k : ℤ) ^ 3 - 4 * k) n = leastPow 3 n) ∧
    (∀ n : ℕ, 1 ≤ n → n ≠ 4 → leastMod (fun k => 16 * (k : ℤ) ^ 3 - 8 * k) n = leastPow 3 n) := by
  sorry

end OMA.S_oeis_a356976
