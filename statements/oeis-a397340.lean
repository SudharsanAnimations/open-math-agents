import Mathlib

/-!
# OEIS A397340: consecutive terms are never coprime

Source: https://oeis.org/A397340
Credit: Sudharsan Rajendiran

A397340 is the lexicographically earliest sequence of distinct squarefree composite numbers such that,
for any prime p, any run of consecutive multiples of p has length exactly 2 (a composite variant of
A338444, itself a squarefree variant of A280864). The entry conjectures that a(n+1) is never coprime
to a(n) (verified for n = 1..2^20).

Conventions: offset 1 (values at index 0 are ignored). A run of consecutive multiples of p has length
exactly 2 iff every term divisible by p has exactly one neighbor divisible by p; for the first term the
only neighbor is a(2), so p | a(1) forces p | a(2). `Valid f` encodes these conditions together with
distinctness and the squarefree composite requirement, and `IsLexEarliest a` says that each a(n) is
the least value v such that some valid sequence agrees with a below n and takes the value v at n.
The conjecture is stated for every sequence with this characterization (the sequence is unique when it
exists; the data are produced by the evident greedy algorithm, which never gets stuck).
-/

namespace OMA.S_oeis_a397340

/-- Admissible sequences: distinct squarefree composite terms, and every multiple of a prime p has
exactly one neighbor that is a multiple of p (runs of length exactly 2). -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → Squarefree (f n) ∧ 1 < f n ∧ ¬ (f n).Prime) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → f m = f n → m = n) ∧
  ∀ n, 1 ≤ n → ∀ p, p.Prime → p ∣ f n →
    (if n = 1 then p ∣ f 2 else Xor' (p ∣ f (n - 1)) (p ∣ f (n + 1)))

/-- `a` is the lexicographically earliest valid sequence (this characterizes A397340). -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → a n = sInf {v : ℕ | ∃ f, Valid f ∧ (∀ i, 1 ≤ i → i < n → f i = a i) ∧ f n = v}

theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ n : ℕ, 1 ≤ n → ¬ Nat.Coprime (a n) (a (n + 1)) := by
  sorry

end OMA.S_oeis_a397340
