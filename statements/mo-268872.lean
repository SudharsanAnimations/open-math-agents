import Mathlib

/-!
# Linear hypergraphs on 2n vertices with edge coloring number 2n are near-pencils

Source: https://mathoverflow.net/questions/268872
Credit: Sudharsan Rajendiran

A linear hypergraph `H = (V, E)` has all edges of size at least `2`, and two distinct edges
share at most one vertex. An edge coloring assigns colors to edges so that distinct intersecting
edges get distinct colors; the edge coloring number is the least positive `n` admitting an edge
coloring with colors `1, ..., n`. A near-pencil is a hypergraph with a vertex `v₀` whose edges
are exactly the pairs `{v₀, v}` for `v ≠ v₀` together with `V \ {v₀}`. The question asks: if `H`
is a linear hypergraph with `|V| = 2n` for some positive `n` and edge coloring number `|V|`,
must `H` be a near-pencil? We state the affirmative answer.

Conventions: the vertex set is `Fin (2 * n)` and the edge set is `E : Finset (Finset (Fin (2 * n)))`
(a set of edges, no repeated edges). Colors are natural numbers below `k` (the colors
`0, ..., k - 1` stand for `1, ..., k`).
-/

namespace OMA.S_mo_268872

/-- `E` is a linear hypergraph on the vertex type `V`. -/
def IsLinear {V : Type} [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  (∀ e ∈ E, 2 ≤ e.card) ∧ ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- `c` is an edge coloring of `E` with the `k` colors `0, ..., k - 1`. -/
def IsEdgeColoring {V : Type} [DecidableEq V] (E : Finset (Finset V)) (k : ℕ)
    (c : Finset V → ℕ) : Prop :=
  (∀ e ∈ E, c e < k) ∧ ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂

/-- The edge coloring number: the least positive `k` admitting an edge coloring with `k` colors. -/
noncomputable def edgeColoringNumber {V : Type} [DecidableEq V] (E : Finset (Finset V)) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ c : Finset V → ℕ, IsEdgeColoring E k c}

/-- `E` is a near-pencil on the finite vertex type `V`. -/
def IsNearPencil {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  ∃ v₀ : V, E = (Finset.univ.erase v₀).image (fun v => ({v₀, v} : Finset V)) ∪ {Finset.univ.erase v₀}

/-- A linear hypergraph on `2n` vertices (`n ≥ 1`) with edge coloring number `2n` is a near-pencil. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ E : Finset (Finset (Fin (2 * n))),
    IsLinear E → edgeColoringNumber E = 2 * n → IsNearPencil E := by
  sorry

end OMA.S_mo_268872
