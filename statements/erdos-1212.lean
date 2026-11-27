import Mathlib

/-!
# Erdős Problem 1212

Source: https://www.erdosproblems.com/1212
Credit: @SudharsanAnimations

Let `G` be the graph with vertex set `{(x, y) ∈ ℕ² : gcd(x, y) = 1}`, where two vertices are
joined when they differ in exactly one coordinate, and there by `±1`. Is there a path `P` going
to infinity in `G` such that, for all `(x, y) ∈ P`, `min(x, y) > 1` and at least one of `x` or
`y` is composite?

We state the affirmative answer: such a path exists. The problem is open; a disproof is the
negation of `main`.

Conventions:
- A path is a sequence `v 0, v 1, …` of vertices of `G` in which consecutive vertices are
  adjacent in `G`. It goes to infinity when it eventually leaves every finite set of vertices,
  i.e. `Tendsto v atTop cofinite`. (Equivalently, after deleting loops, a one-way infinite
  simple path: `G` is locally finite.)
- `ℕ` means the positive integers; the condition `min(x, y) > 1` makes both coordinates at
  least `2` anyway.
- A natural number `m` is composite when `1 < m` and `m` is not prime.
-/

namespace OMA.S_erdos_1212

open Filter

/-- The vertices of `G`: pairs of positive integers with `gcd(x, y) = 1`. -/
def IsVertex (v : ℕ × ℕ) : Prop :=
  0 < v.1 ∧ 0 < v.2 ∧ Nat.gcd v.1 v.2 = 1

/-- Adjacency in `G`: the two pairs differ in exactly one coordinate, by `±1`. -/
def Adj (v w : ℕ × ℕ) : Prop :=
  (v.1 = w.1 ∧ (w.2 = v.2 + 1 ∨ v.2 = w.2 + 1)) ∨
  (v.2 = w.2 ∧ (w.1 = v.1 + 1 ∨ v.1 = w.1 + 1))

/-- `m` is composite. -/
def IsComposite (m : ℕ) : Prop := 1 < m ∧ ¬ m.Prime

/-- Erdős Problem 1212, affirmative form. -/
theorem main : ∃ v : ℕ → ℕ × ℕ,
    (∀ i, IsVertex (v i)) ∧
    (∀ i, Adj (v i) (v (i + 1))) ∧
    Tendsto v atTop cofinite ∧
    (∀ i, 1 < min (v i).1 (v i).2 ∧ (IsComposite (v i).1 ∨ IsComposite (v i).2)) := by
  sorry

end OMA.S_erdos_1212
