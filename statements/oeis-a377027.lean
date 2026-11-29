import Mathlib

/-!
# OEIS A377027: a self-referential sequence with a reset clause

Source: https://oeis.org/A377027
Credit: Sudharsan Rajendiran

`a(1) = 1`. For `n > 1`: if `a(n-1)` is a novel term (it occurs exactly once among `a(1..n-1)`),
then `a(n) = a(a(n-1))`; if `a(n-1)` has been seen `k > 1` times (including `a(n-1)` itself) and
`k*a(n-1) < n`, then `a(n) = k*a(n-1)`; else `a(n) = 1`. David James Sycamore conjectures (Oct 2024)
that the clause `a(n) = 1` (the case `k > 1` and `k*a(n-1) ≥ n`) is invoked infinitely many times, and
that consequently every positive integer occurs infinitely many times in the sequence. We state both
conjectures as a conjunction.

Conventions: `tab N` is the list `[a(1), ..., a(N+1)]`, built by appending `next l` to `l`, where for
`l = [a(1), ..., a(n-1)]` the value `next l` is `a(n)` (`l.getD i 0` is `a(i+1)`); `a n = (tab n).getD (n-1) 0`
for `n ≥ 1`. In the novel case `a(n-1) ≤ n - 1`, so `a(a(n-1))` is already defined.
-/

namespace OMA.S_oeis_a377027

/-- The next term `a(n)` from the list `l = [a(1), ..., a(n-1)]` (`l` nonempty). -/
def next (l : List ℕ) : ℕ :=
  let n := l.length + 1
  let p := l.getD (l.length - 1) 0
  let k := l.count p
  if k = 1 then l.getD (p - 1) 0 else if k * p < n then k * p else 1

/-- `tab N = [a(1), ..., a(N+1)]`. -/
def tab : ℕ → List ℕ
  | 0 => [1]
  | N + 1 => tab N ++ [next (tab N)]

/-- A377027(n) for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

/-- The number of times `a(n-1)` occurs among `a(1), ..., a(n-1)`. -/
def seen (n : ℕ) : ℕ := ((Finset.Icc 1 (n - 1)).filter (fun j => a j = a (n - 1))).card

/-- At step `n ≥ 2` the clause `a(n) = 1` is invoked: `a(n-1)` was seen `k > 1` times and
`k*a(n-1) ≥ n`. -/
def ClauseAt (n : ℕ) : Prop := 2 ≤ n ∧ 1 < seen n ∧ n ≤ seen n * a (n - 1)

theorem main :
    Set.Infinite {n : ℕ | ClauseAt n} ∧
      ∀ m : ℕ, 1 ≤ m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m} := by
  sorry

end OMA.S_oeis_a377027
