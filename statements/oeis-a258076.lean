import Mathlib

/-!
# OEIS A258076: Thue-Morse controlled share-a-factor / coprime sequence

Source: https://oeis.org/A258076
Credit: Sudharsan Rajendiran

A258076 is defined by `a(0) = 1`, `a(1) = 2`, and for `n ≥ 2`, `a(n)` is the smallest number not
already used which shares a factor with `a(n-1)` if `T(n-1) = T(n)`, and otherwise is relatively
prime to `a(n-1)`, where `T` is the Thue-Morse sequence A010060. The entry conjectures that the
sequence is a permutation of the positive integers, and that the primes appear in the natural
order. We state both as a conjunction.

Conventions: `T n` is the binary digit sum of `n` modulo `2`. Numbers are positive integers (the
value `0` is excluded from the candidates). The sequence is built as a list of its terms
(`terms k` holds `a(0), ..., a(k+1)`); offset 0. Sharing a factor is `1 < Nat.gcd`. Primes in
natural order: if `a(m)` and `a(n)` are primes with `a(m) < a(n)`, then `m < n`.
-/

namespace OMA.S_oeis_a258076

/-- The Thue-Morse sequence A010060. -/
def T (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum % 2

/-- The next term after the list `L` of terms `a(0), ..., a(n-1)` (with `n = L.length`). -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {k | 0 < k ∧ k ∉ L ∧
    (1 < Nat.gcd k (L.getLastD 0) ↔ T (L.length - 1) = T L.length)}

/-- `terms k` is the list `[a(0), ..., a(k+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => terms k ++ [next (terms k)]

/-- A258076(n), offset 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms n).getD n 0

theorem main :
    Set.BijOn a Set.univ {m | 1 ≤ m} ∧
      ∀ m n : ℕ, (a m).Prime → (a n).Prime → a m < a n → m < n := by
  sorry

end OMA.S_oeis_a258076
