import Mathlib

/-!
# OEIS A353071: maximum number of clicks needed to solve a solvable Lights Out problem

Source: https://oeis.org/A353071
Credit: Sudharsan Rajendiran

On the `n X n` Lights Out grid, clicking a cell toggles it and its orthogonal neighbours. A353071(n)
is the maximum, over all solvable configurations, of the least number of clicks solving it. A159257(n)
is the rank deficiency of the Lights Out problem of size `n`. The entry conjectures:
* if `A159257(n) = 2`, then `n = 6k-1` for some integer `k`;
* if `A159257(n) = 4`, then `n = 5k-1` for some integer `k`, and `a(n) = 17k^2 - 10k`;
* if `A159257(n) = 6`, then `n = 12k-1` for some integer `k`, and `a(n) = 88k^2 - 24k + 1`;
* if `A159257(n) = 8`, then `n = 10k-1` or `n = 17k-1` for some integer `k`; if `n = 10k-1` then
  `a(n) = 60k^2 - 20k - 3`, and if `n = 17k-1` then `a(n) = 161k^2 - 34k - 3`;
* if `A159257(n) = 10`, then `n = 30k-1` for some integer `k`, and `a(n) = 506k^2 - 60k - 3`.
We state all of them as a conjunction, for all `n ≥ 1`.

Conventions: cells are `Fin n × Fin n`; the Lights Out matrix `M` over `ZMod 2` has entry `1` at
`(p, q)` iff `q = p` or `q` is orthogonally adjacent to `p`. A click pattern is `x : cells → ZMod 2`
(clicking a cell twice has no effect), it turns the all-off grid into `M.mulVec x`, and its number of
clicks is the number of cells with `x ≠ 0`. The rank deficiency is `n^2 - rank M`. `a n` is the
supremum over solvable configurations `b` (those in the range of `M.mulVec`) of the least number of
clicks of a pattern `x` with `M.mulVec x = b`. Integers `k` are in `ℤ`; for `n ≥ 1` they are
automatically positive.
-/

namespace OMA.S_oeis_a353071

/-- Cells `q` affected by clicking `p`: `p` itself and its orthogonal neighbours. -/
abbrev Near {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p = q ∨ (p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)) ∨
    (p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1))

/-- The Lights Out matrix of the `n X n` grid over `ZMod 2`. -/
def M (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 2) :=
  Matrix.of fun p q => if Near p q then 1 else 0

/-- A159257(n): the rank deficiency of the Lights Out problem of size `n`. -/
noncomputable def d (n : ℕ) : ℕ := n ^ 2 - (M n).rank

/-- Number of clicks of a click pattern. -/
def clicks {n : ℕ} (x : Fin n × Fin n → ZMod 2) : ℕ := (Finset.univ.filter (fun p => x p ≠ 0)).card

/-- The least number of clicks solving the configuration `b`. -/
noncomputable def minClicks {n : ℕ} (b : Fin n × Fin n → ZMod 2) : ℕ :=
  sInf {c : ℕ | ∃ x, (M n).mulVec x = b ∧ clicks x = c}

/-- A353071(n): the maximum over solvable configurations of the least number of clicks. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {w : ℕ | ∃ b : Fin n × Fin n → ZMod 2, (∃ x, (M n).mulVec x = b) ∧ minClicks b = w}

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (d n = 2 → ∃ k : ℤ, (n : ℤ) = 6 * k - 1) ∧
      (d n = 4 → ∃ k : ℤ, (n : ℤ) = 5 * k - 1 ∧ (a n : ℤ) = 17 * k ^ 2 - 10 * k) ∧
      (d n = 6 → ∃ k : ℤ, (n : ℤ) = 12 * k - 1 ∧ (a n : ℤ) = 88 * k ^ 2 - 24 * k + 1) ∧
      (d n = 8 →
        (∃ k : ℤ, (n : ℤ) = 10 * k - 1 ∨ (n : ℤ) = 17 * k - 1) ∧
        (∀ k : ℤ, (n : ℤ) = 10 * k - 1 → (a n : ℤ) = 60 * k ^ 2 - 20 * k - 3) ∧
        (∀ k : ℤ, (n : ℤ) = 17 * k - 1 → (a n : ℤ) = 161 * k ^ 2 - 34 * k - 3)) ∧
      (d n = 10 → ∃ k : ℤ, (n : ℤ) = 30 * k - 1 ∧ (a n : ℤ) = 506 * k ^ 2 - 60 * k - 3) := by
  sorry

end OMA.S_oeis_a353071
