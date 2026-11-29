import Mathlib

/-!
# OEIS A256366: primes arising in A256189 as gcd(A(n-2), A(n))

Source: https://oeis.org/A256366
Credit: Sudharsan Rajendiran

A256189 is defined by `A(n) = n` for `n ≤ 3`; for `n ≥ 4`, `A(n)` is the smallest number not occurring
earlier such that `gcd(A(n-2), A(n))` is prime and `gcd(A(n-1), A(n)) = 1`. A256366 lists the primes
`gcd(A(n-2), A(n))` for `n > 3` (offset 2, so `A256366(k) = gcd(A(k), A(k+2))`).
Vladimir Shevelev (Mar 2015) conjectured that this sequence contains all primes and that their first
appearances are in the natural order. We state both parts as a conjunction.

Conventions: `terms k` is the list `[A(k+3), ..., A(2), A(1)]` (newest first); the next term is the
least `m` not in the list with `gcd(A(n-2), m)` prime and `gcd(A(n-1), m) = 1`. `g n = gcd(A(n-2), A(n))`.
-/

namespace OMA.S_oeis_a256366

/-- The next term of A256189 given the list of earlier terms, newest first. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | m ∉ l ∧ (Nat.gcd (l.getD 1 0) m).Prime ∧ Nat.gcd (l.headD 0) m = 1}

/-- `terms k = [A(k+3), ..., A(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A256189(n) for `n ≥ 1`. -/
noncomputable def A (n : ℕ) : ℕ :=
  if n ≤ 3 then n else (terms (n - 3)).headD 0

/-- `g n = gcd(A(n-2), A(n))`; A256366 is `g 4, g 5, g 6, ...`. -/
noncomputable def g (n : ℕ) : ℕ := Nat.gcd (A (n - 2)) (A n)

theorem main :
    (∀ p : ℕ, p.Prime → ∃ n, 4 ≤ n ∧ g n = p) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → ∀ m, 4 ≤ m → g m = q →
      ∃ k, 4 ≤ k ∧ k < m ∧ g k = p) := by
  sorry

end OMA.S_oeis_a256366
