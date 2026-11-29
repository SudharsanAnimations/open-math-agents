import Mathlib

/-!
# OEIS A164901: smallest integer coprime to all sums of two distinct earlier terms

Source: https://oeis.org/A164901
Credit: Sudharsan Rajendiran

A164901 is defined by `a(1) = 1`, `a(2) = 2`, and for `n ≥ 3`, `a(n)` is the smallest integer
greater than `a(n-1)` that is coprime to every sum of two distinct earlier terms. Rick L. Shepherd
conjectured (Sep 03 2009) that no two consecutive primes are absent from this sequence, other than
`3` and `5`.

Conventions: the sequence is built as a list of its terms (`terms k` holds `a(1), ..., a(k+2)`);
`a n` reads the `n`-th term (offset 1), with junk value `0` at `n = 0`. Two distinct earlier terms
means terms at two different indices. Consecutive primes `p < q` means both are prime and no prime
lies strictly between them.
-/

namespace OMA.S_oeis_a164901

/-- The next term after the list `L` (of the terms so far): the least `m` larger than the last
term that is coprime to `L[i] + L[j]` for all indices `i < j`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m | L.getLastD 0 < m ∧
    ∀ i j : ℕ, i < j → j < L.length → Nat.Coprime m (L.getD i 0 + L.getD j 0)}

/-- `terms k` is the list `[a(1), ..., a(k+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => terms k ++ [next (terms k)]

/-- A164901(n), offset 1 (junk value `0` at `n = 0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms n).getD (n - 1) 0

/-- `q` is the prime immediately following the prime `p`. -/
def ConsecPrimes (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime

theorem main :
    ∀ p q : ℕ, ConsecPrimes p q → (p, q) ≠ (3, 5) →
      ¬ ((∀ n, 1 ≤ n → a n ≠ p) ∧ (∀ n, 1 ≤ n → a n ≠ q)) := by
  sorry

end OMA.S_oeis_a164901
