import Mathlib

/-!
# OEIS A210467: least prime 2 (mod 3) whose scaled gap interval holds exactly one such prime

Source: https://oeis.org/A210467
Credit: Sudharsan Rajendiran

Let `p_(3,2)(m)` be the `m`-th prime `≡ 2 (mod 3)`. For `n ≥ 2`, A210467(n) is the smallest
`p_(3,2)(m)` such that the open interval `(p_(3,2)(m) n, p_(3,2)(m+1) n)` contains exactly one
prime `≡ 2 (mod 3)`. The entry conjectures:
(1) if `q` is the nearest prime `> a(n)`, then `q - a(n) = 2` or `6`, and both cases occur
infinitely many times; (2) if `q - a(n) = 2`, then `q + 4` is also prime (so `q, q+4` are cousin
primes).

Conventions: `P k` is the `k`-th prime `≡ 2 (mod 3)`, indexed from `0` (`P 0 = 2`).
`q n` is the least prime `> a n`. Since `a(2) = a(3) = 2` (for which `q - a = 1`), part (1)
cannot hold for `n = 2, 3`; we state the `{2, 6}` claim for `n ≥ 4` (the data are consistent
with that), and the infinitude and cousin-prime parts over the indices `n ≥ 2`.
-/

namespace OMA.S_oeis_a210467

/-- The `k`-th prime congruent to `2` modulo `3` (0-indexed). -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ p % 3 = 2) k

/-- The number of primes `≡ 2 (mod 3)` in the open interval `(P m * n, P (m+1) * n)`. -/
noncomputable def cnt (n m : ℕ) : ℕ :=
  ((Finset.Ioo (P m * n) (P (m + 1) * n)).filter (fun q => q.Prime ∧ q % 3 = 2)).card

/-- A210467(n): the smallest `P m` with exactly one prime `≡ 2 (mod 3)` in that interval. -/
noncomputable def a (n : ℕ) : ℕ := P (sInf {m : ℕ | cnt n m = 1})

/-- The nearest prime greater than `a n`. -/
noncomputable def q (n : ℕ) : ℕ := sInf {r : ℕ | r.Prime ∧ a n < r}

theorem main :
    (∀ n : ℕ, 4 ≤ n → q n - a n = 2 ∨ q n - a n = 6) ∧
    Set.Infinite {n : ℕ | 2 ≤ n ∧ q n - a n = 2} ∧
    Set.Infinite {n : ℕ | 2 ≤ n ∧ q n - a n = 6} ∧
    (∀ n : ℕ, 2 ≤ n → q n - a n = 2 → (q n + 4).Prime) := by
  sorry

end OMA.S_oeis_a210467
