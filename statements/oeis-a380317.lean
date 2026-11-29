import Mathlib

/-!
# OEIS A380317: lexicographically earliest sequence equal to the run lengths of its first differences

Source: https://oeis.org/A380317
Credit: Sudharsan Rajendiran

A380317 is the lexicographically earliest sequence of positive integers which is identical to the
sequence of run lengths of its own first differences. Dominic McCarty conjectured (Feb 2025) that
every positive integer eventually appears in it.

Conventions: the OEIS offset is 1; here a sequence is `s : ℕ → ℕ` with `s 0 = a(1)`. The first
differences are `d j = s (j+1) - s j` (in `ℤ`). With all terms positive, the run lengths of `d` equal
`s` exactly when, writing `B k = s 0 + ... + s (k-1)`, the difference sequence is constant on each
block `[B k, B (k+1))` and changes value between consecutive blocks. Lexicographic order on
sequences is the usual one: `t` is smaller than `s` if they agree below some index `k` and
`t k < s k`. The conjecture is stated for every lexicographically least sequence with the property
(there is at most one, and the OEIS sequence is it).
-/

namespace OMA.S_oeis_a380317

/-- First differences `d j = s (j+1) - s j`, as integers. -/
def diff (s : ℕ → ℕ) (j : ℕ) : ℤ := (s (j + 1) : ℤ) - s j

/-- Block boundaries `B k = s 0 + ... + s (k-1)`. -/
def bnd (s : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, s i

/-- `s` is a sequence of positive integers equal to the run lengths of its first differences. -/
def IsSelfRL (s : ℕ → ℕ) : Prop :=
  (∀ n, 0 < s n) ∧
    ∀ k, (∀ j, bnd s k ≤ j → j < bnd s (k + 1) → diff s j = diff s (bnd s k)) ∧
      diff s (bnd s (k + 1) - 1) ≠ diff s (bnd s (k + 1))

/-- Strict lexicographic order on sequences. -/
def LexLt (t s : ℕ → ℕ) : Prop :=
  ∃ k, (∀ i < k, t i = s i) ∧ t k < s k

/-- `s` is the lexicographically earliest sequence with the self run-length property. -/
def IsLexEarliest (s : ℕ → ℕ) : Prop :=
  IsSelfRL s ∧ ∀ t, IsSelfRL t → ¬ LexLt t s

theorem main : ∀ s : ℕ → ℕ, IsLexEarliest s → ∀ m : ℕ, 0 < m → ∃ n, s n = m := by
  sorry

end OMA.S_oeis_a380317
