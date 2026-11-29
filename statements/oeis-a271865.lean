import Mathlib

/-!
# OEIS A271865: Recursive reversal sequence based on A000124 and A004738

Source: https://oeis.org/A271865
Credit: Sudharsan Rajendiran

Start with the natural numbers 1, 2, 3, ... arranged in positions 1, 2, 3, .... For j = 1, 2, 3, ...,
read k = a(A004738(j)) (the entry currently at position A004738(j), which is already final since
A004738(j) <= j) and reverse the order of the k entries at positions j+1, ..., j+k. Position n is
never touched after step n-1, and a(n) is its final entry (this is the construction in the
entry's example, which reproduces the data 1, 2, 4, 3, 6, 9, 7, 8, 10, 13, ...). A004738 is the concatenation of the blocks 1, 2, ..., m, m-1, ..., 2 for m >= 2 (1, 2; 1, 2, 3, 2; ...).
Max Barrentine (Apr 2016): this sequence is conjectured to be a permutation of the natural numbers.

Conventions: s j p is the entry at position p after j steps (s 0 = id); a n = s (n-1) n for n >= 1.
The permutation claim is Set.BijOn a {n | 1 <= n} {m | 1 <= m}.
-/

namespace OMA.S_oeis_a271865

/-- A004738(n) for n >= 1: the concatenation of the blocks 1, 2, ..., m, m-1, ..., 2 for m >= 2 (1, 2; 1, 2, 3, 2; ...). -/
def idx (n : ℕ) : ℕ :=
  ((List.range (n + 1)).flatMap fun i => (List.range (i + 2)).map (· + 1) ++ (List.range i).map fun t => i + 1 - t).getD (n - 1) 0

/-- Reverse the len entries of the arrangement s at positions start, ..., start + len - 1. -/
def rev (s : ℕ → ℕ) (start len : ℕ) (p : ℕ) : ℕ :=
  if start ≤ p ∧ p < start + len then s (2 * start + len - 1 - p) else s p

/-- The arrangement after j steps: step j+1 reverses k = s j (idx (j+1)) entries from j+2. -/
def s : ℕ → ℕ → ℕ
  | 0 => id
  | j + 1 => rev (s j) (j + 2) (s j (idx (j + 1)))

/-- A271865(n): the entry at position n once it is final (after step n-1). -/
def a (n : ℕ) : ℕ := s (n - 1) n

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a271865
