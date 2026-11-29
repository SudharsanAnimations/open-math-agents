import Mathlib

/-!
# OEIS A352189: index of the n-th prime in A352187, and the records of A352188

Source: https://oeis.org/A352189
Credit: Sudharsan Rajendiran

A352187 is defined by `b(1) = 1`, `b(2) = 2`, and thereafter `b(n)` is the smallest number `m`
not yet in the sequence such that `gcd(m, b(n-1)) > 1` and `gcd(m, b(n-2)) = 1`, except that the
second condition is ignored if it would imply that no choice for `m` were possible. A352188(n)
is when `n` appears in A352187 (or `-1` if `n` never appears), and A352189(n) (offset 1) is the
index of the `n`-th prime in A352187, i.e. A352188(prime(n)).

The entry conjectures that A352189, prefixed by 1, gives the RECORDS transform of A352188 (the
sequence of its record values). We state: the record values of A352188 are exactly `1` and the
terms of A352189 (as sets of values; record values occur in increasing order, and so do the
listed terms of A352189).

Conventions: `tab n` is the list `[b(1), ..., b(n)]`; positive numbers only. `when n` is
A352188(n) as an integer: the least `i ≥ 1` with `b(i) = n`, or `-1` if there is none. A record
of A352188 occurs at `n ≥ 1` when `when m < when n` for all `1 ≤ m < n`; its value is
`when n`. A352189(k) for `k ≥ 1` is `when (Nat.nth Nat.Prime (k - 1))`.
-/

namespace OMA.S_oeis_a352189

open Classical in
/-- `tab n = [b(1), ..., b(n)]`, the first `n` terms of A352187. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [1, 2]
  | n + 3 =>
    let t := tab (n + 2)
    let x := t.getD (n + 1) 0
    let y := t.getD n 0
    t ++ [if ∃ m : ℕ, 1 ≤ m ∧ m ∉ t ∧ 1 < Nat.gcd m x ∧ Nat.gcd m y = 1 then
        sInf {m : ℕ | 1 ≤ m ∧ m ∉ t ∧ 1 < Nat.gcd m x ∧ Nat.gcd m y = 1}
      else sInf {m : ℕ | 1 ≤ m ∧ m ∉ t ∧ 1 < Nat.gcd m x}]

/-- `b i = A352187(i)` for `i ≥ 1`. -/
noncomputable def b (i : ℕ) : ℕ := (tab i).getD (i - 1) 0

open Classical in
/-- A352188(n): the least `i ≥ 1` with `b(i) = n`, or `-1` if `n` never appears. -/
noncomputable def when (n : ℕ) : ℤ :=
  if h : ∃ i : ℕ, 1 ≤ i ∧ b i = n then (Nat.find h : ℤ) else -1

/-- A352189(k) for `k ≥ 1`: the index in A352187 of the `k`-th prime. -/
noncomputable def a (k : ℕ) : ℤ := when (Nat.nth Nat.Prime (k - 1))

/-- A record of A352188 occurs at `n ≥ 1`. -/
def IsRecord (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → when m < when n

theorem main :
    ∀ v : ℤ, (∃ n : ℕ, IsRecord n ∧ when n = v) ↔ (v = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ a k = v) := by
  sorry

end OMA.S_oeis_a352189
