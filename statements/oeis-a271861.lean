import Mathlib

/-!
# OEIS A271861: Recursive sequence based on the central polygonal numbers and A002260

Source: https://oeis.org/A271861
Credit: Sudharsan Rajendiran

Start with the natural numbers 1, 2, 3, ... in order. For n = 1, 2, 3, ..., the first n positions
are final (a(1), ..., a(n) are the entries there), and step n reverses the order of the next
a(A002260(n)) entries, i.e. the block at positions n+1, ..., n+r with r = a(A002260(n)). Here
A002260 is the triangle read by rows T(m,k) = k, i.e. 1; 1,2; 1,2,3; ... (offset 1). The OEIS entry
conjectures that the resulting sequence a is a permutation of the natural numbers (positive
integers, offset 1).

Conventions: `st k : ℕ → ℕ` is the arrangement (position ↦ entry, 1-indexed; position 0 unused)
after steps 1, ..., k, with `st 0 = id`. Step n reverses positions n+1, ..., n+r, sending position
i to 2n+r+1-i. Step n only changes positions > n, so a(n) = `st n n`; the length r used at step
k+1 is a(A002260(k+1)), read from `st k` at position A002260(k+1) ≤ k+1, which is already final.
`A002260 n = n - m(m+1)/2` with m the largest integer such that m(m+1)/2 < n. These definitions
reproduce all 68 listed terms (checked numerically). The permutation claim is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a271861

/-- A002260(n) (offset 1): the triangle 1; 1,2; 1,2,3; ... read by rows. -/
def A002260 (n : ℕ) : ℕ :=
  n - Nat.findGreatest (fun m => m * (m + 1) / 2 < n) n *
    (Nat.findGreatest (fun m => m * (m + 1) / 2 < n) n + 1) / 2

/-- Reverse the block of `L` at positions `n+1, ..., n+r`. -/
def revBlock (L : ℕ → ℕ) (n r : ℕ) : ℕ → ℕ :=
  fun i => if n + 1 ≤ i ∧ i ≤ n + r then L (2 * n + r + 1 - i) else L i

/-- The arrangement after steps 1, ..., k (position ↦ entry, 1-indexed). -/
def st : ℕ → ℕ → ℕ
  | 0 => id
  | k + 1 => revBlock (st k) (k + 1) (st k (A002260 (k + 1)))

/-- A271861(n) (offset 1): the entry at position n, which is final after step n. -/
def a (n : ℕ) : ℕ := st n n

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a271861
