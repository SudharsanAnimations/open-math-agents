import Mathlib

/-!
# OEIS A279683: total number of moves of MTF sort over all permutations

Source: https://oeis.org/A279683
Credit: Sudharsan Rajendiran

A279683(n) is the number of move operations required to sort all permutations of `[n]` by MTF sort,
where in MTF sort the first element that is smaller than its predecessor is moved to the front,
repeatedly (until the list is sorted). Amiram Eldar and Thomas Ordowski conjectured (Jan 15 2020)
that the primes `p` such that `p^4` divides `a(p)` are exactly the Wolstenholme primes (A088164),
the primes `p` with `binomial(2p-1, p-1) = 1 (mod p^4)`.

Conventions: a permutation `σ` of `Fin n` is read as the list `σ 0 + 1, ..., σ (n-1) + 1`. One MTF
step finds the first index `i > 0` with `l[i] < l[i-1]` and moves `l[i]` to the front; the number
of moves of a list is the least `k` such that after `k` steps there is no such index (the list is
sorted). `a n` is the sum of the number of moves over all `n!` permutations.
-/

namespace OMA.S_oeis_a279683

/-- The first index `i > 0` with `l[i] < l[i-1]`, if any. -/
def firstDescent (l : List ℕ) : Option ℕ :=
  (List.range l.length).find? fun i => decide (0 < i ∧ l.getD i 0 < l.getD (i - 1) 0)

/-- One step of MTF sort: move the first element smaller than its predecessor to the front. -/
def mtfStep (l : List ℕ) : List ℕ :=
  match firstDescent l with
  | none => l
  | some i => l.getD i 0 :: l.eraseIdx i

/-- The number of move operations MTF sort performs on `l`. -/
noncomputable def moves (l : List ℕ) : ℕ :=
  sInf {k | firstDescent (mtfStep^[k] l) = none}

/-- A279683(n): the total number of MTF moves over all permutations of `[n]`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), moves (List.ofFn fun i => (σ i : ℕ) + 1)

/-- A Wolstenholme prime (A088164): a prime `p` with `binomial(2p-1, p-1) = 1 (mod p^4)`. -/
def IsWolstenholmePrime (p : ℕ) : Prop :=
  p.Prime ∧ p ^ 4 ∣ (2 * p - 1).choose (p - 1) - 1

theorem main : ∀ p : ℕ, p.Prime → (p ^ 4 ∣ a p ↔ IsWolstenholmePrime p) := by
  sorry

end OMA.S_oeis_a279683
