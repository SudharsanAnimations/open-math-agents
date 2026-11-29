import Mathlib

/-!
# OEIS A251621: run lengths in A249943

Source: https://oeis.org/A251621
Credit: Sudharsan Rajendiran

A098550 is the Yellowstone permutation: `y(1), y(2), y(3) = 1, 2, 3`, and for `n > 3`, `y(n)` is the
smallest positive number not yet used with `gcd(y(n), y(n-1)) = 1` and `gcd(y(n), y(n-2)) > 1`.
A249943(n) is the smallest `k` such that `1, ..., n` all appear among `y(1), ..., y(k)` (or 0 if
there is none), and A251621 lists the run lengths of A249943 (offset 1; data 1, 1, 1, 1, 1, 1, 3, 1,
2, 4, ...). Vladimir Shevelev conjectured (Dec 07 2014) that for `n ≥ 13`, `a(n) = A001223(n-5)`,
i.e. `a(n) = prime(n-4) - prime(n-5)`.

Conventions: A249943 is nondecreasing (the defining sets shrink as `n` grows), so its runs are
exactly the maximal blocks of equal values; the `n`-th run length is the number of indices
`m ≥ 1` whose value is the `n`-th smallest value taken by A249943 on `m ≥ 1`
(`Nat.nth` is 0-indexed). `Nat.nth Nat.Prime k` is the `(k+1)`-st prime, so
`A001223(n-5) = Nat.nth Nat.Prime (n-5) - Nat.nth Nat.Prime (n-6)`.
-/

namespace OMA.S_oeis_a251621

/-- The Yellowstone term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.gcd m (l.getD 0 0) = 1 ∧ 1 < Nat.gcd m (l.getD 1 0)}

/-- The first `j + 3` terms of A098550, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | j + 1 => next (terms j) :: terms j

/-- A098550(n) for `n ≥ 1` (`y 0 = 0` is a placeholder). -/
noncomputable def y (n : ℕ) : ℕ := if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

/-- A249943(n): the least `k` with `{1, ..., n} ⊆ {y 1, ..., y k}`, or 0 if none. -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y j = i}

/-- The values taken by A249943 at indices `m ≥ 1`. -/
def IsValue (v : ℕ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ b m = v

/-- A251621(n) for `n ≥ 1`: the length of the `n`-th run of A249943, i.e. the number of indices
`m ≥ 1` at which A249943 takes its `n`-th smallest value. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {m : ℕ | 1 ≤ m ∧ b m = Nat.nth IsValue (n - 1)}

theorem main :
    ∀ n : ℕ, 13 ≤ n → a n = Nat.nth Nat.Prime (n - 5) - Nat.nth Nat.Prime (n - 6) := by
  sorry

end OMA.S_oeis_a251621
