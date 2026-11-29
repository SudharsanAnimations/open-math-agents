import Mathlib

/-!
# OEIS A284785: a(n) = rad(A280864(n))

Source: https://oeis.org/A284785
Credit: Sudharsan Rajendiran

A280864 is the lexicographically earliest infinite sequence of distinct positive terms such
that, for any prime `p`, any run of consecutive multiples of `p` has length exactly 2
(equivalently, each multiple of `p` has exactly one neighbor that is also a multiple of `p`).
A284785(n) is the squarefree kernel `rad(A280864(n))`. The entry conjectures that all odd
squarefree numbers `> 1` appear infinitely often in A284785, and remarks that if so, A280864 is a
permutation of the positive integers. We state both: the conjecture, and the implication.

Conventions: a candidate sequence is `f : ℕ → ℕ` with `f i` standing for the term with index
`i + 1`. `Valid f`: `f` is injective with positive values, and for every prime `p` and every `i`
with `p ∣ f i`, exactly one of the neighbors (`f (i - 1)` when `i > 0`, and `f (i + 1)`) is a
multiple of `p`. Lexicographically earliest is formalized greedily (as in the approved A329425
statement): each term is the least value keeping the prefix extendable to a valid sequence.
`A280864 n` and `a n` use the OEIS offset 1. `rad n` is the product of the distinct primes
dividing `n`.
-/

namespace OMA.S_oeis_a284785

/-- Distinct positive terms, and every multiple of a prime `p` has exactly one neighbor that is
also a multiple of `p`. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ (∀ i, 0 < f i) ∧
    ∀ p i : ℕ, p.Prime → p ∣ f i → (Xor (0 < i ∧ p ∣ f (i - 1)) (p ∣ f (i + 1)))

/-- The list `l` is the beginning of some valid sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f i = l.getD i 0

/-- `terms k`: the first `k` terms of A280864, each the least value keeping the prefix
extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A280864(n), offset 1. -/
noncomputable def A280864 (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- The squarefree kernel of `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- A284785(n) = rad(A280864(n)), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := rad (A280864 n)

theorem main :
    (∀ m : ℕ, 1 < m → Odd m → Squarefree m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m}) ∧
    ((∀ m : ℕ, 1 < m → Odd m → Squarefree m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m}) →
      Set.BijOn A280864 (Set.Ici 1) (Set.Ici 1)) := by
  sorry

end OMA.S_oeis_a284785
