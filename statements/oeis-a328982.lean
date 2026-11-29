import Mathlib

/-!
# OEIS A328982: the numbers 5m+2 together with 5m-2+eps, conjectured negated negative differences of A328190

Source: https://oeis.org/A328982
Credit: Sudharsan Rajendiran

A328982 is the sorted list of the numbers `5m+2` (`m >= 0`) together with the numbers `5m-2+eps`
(`m >= 1`), where `eps = 1` if the binary expansion of `m` ends in an odd number of 0's and `eps = 0`
otherwise. N. J. A. Sloane conjectured (Nov 06 2019) that these are exactly the numbers `k` such
that `-k` is a term of A328196, the first differences of A328190. A328190 is the lexicographically
earliest infinite sequence of distinct positive integers such that the sequence and its first
differences have no values in common.

Conventions: the binary expansion of `m >= 1` ends in exactly `padicValNat 2 m` zeros. For A328190
we take the reading that matches its data (checked against all listed terms, which are exactly the
greedy choices under this reading): the terms are distinct positive integers, the (signed) first
differences are pairwise distinct, and no first difference equals a term. (With repeated
differences allowed, the greedy choice would be `a(3) = 5` instead of `7`.) The OEIS offset of
A328190 is 1; here a sequence is `s : ℕ → ℕ` with `s 0 = a(1)`, and its first differences are
`(s (n+1) : ℤ) - s n`. Lexicographic order: `t` is smaller than `s` if they agree below some index
`k` and `t k < s k`. The conjecture is stated for every lexicographically least valid sequence
(there is at most one, and A328190 is it).
-/

namespace OMA.S_oeis_a328982

/-- `eps m = 1` if the binary expansion of `m` ends in an odd number of 0's, else `0`. -/
def eps (m : ℕ) : ℕ := if Odd (padicValNat 2 m) then 1 else 0

/-- Membership in A328982: `k = 5m+2` with `m >= 0`, or `k = 5m-2+eps(m)` with `m >= 1`. -/
def InA328982 (k : ℕ) : Prop :=
  (∃ m : ℕ, k = 5 * m + 2) ∨ ∃ m : ℕ, 1 ≤ m ∧ k + 2 = 5 * m + eps m

/-- The first differences of `s`. -/
def diff (s : ℕ → ℕ) (n : ℕ) : ℤ := (s (n + 1) : ℤ) - s n

/-- `s` consists of distinct positive integers, has distinct first differences, and no first
difference is a term. -/
def IsValid (s : ℕ → ℕ) : Prop :=
  (∀ n, 0 < s n) ∧ Function.Injective s ∧ Function.Injective (diff s) ∧
    ∀ n m, diff s n ≠ (s m : ℤ)

/-- Strict lexicographic order on sequences. -/
def LexLt (t s : ℕ → ℕ) : Prop :=
  ∃ k, (∀ i < k, t i = s i) ∧ t k < s k

/-- `s` is the lexicographically earliest valid sequence (A328190). -/
def IsLexEarliest (s : ℕ → ℕ) : Prop :=
  IsValid s ∧ ∀ t, IsValid t → ¬ LexLt t s

theorem main : ∀ s : ℕ → ℕ, IsLexEarliest s →
    ∀ k : ℕ, (∃ n, diff s n = -(k : ℤ)) ↔ InA328982 k := by
  sorry

end OMA.S_oeis_a328982
