import Mathlib

/-!
# MathOverflow 199128: Linear intersection number and coloring number

Source: https://mathoverflow.net/questions/199128
Credit: Sudharsan Rajendiran

A linear hypergraph `π = (X, L)` has `X ≠ ∅` and `L ⊆ 𝒫(X)` with `|e| ≥ 2` for `e ∈ L` and
`|e₁ ∩ e₂| ≤ 1` for distinct `e₁, e₂ ∈ L`; its graph `G_π` has vertex set `L`, with distinct edges
adjacent when they meet. The linear intersection number `ℓ(G)` is the least `|X|` over linear
hypergraphs with `G_π ≅ G`, and the coloring number is `col(G) = max {δ(H) : H ⊆ G} + 1`. The question
asks: is there a graph `G` with `col(G) > ℓ(G)`? We state that there is a finite nonempty such graph.

Conventions: the question notes that for infinite graphs `ℓ(G) = |V(G)|`, so we consider finite graphs
on `Fin n`, `n ≥ 1`; `X` is `Fin m` with `m ≥ 1`. The maximum of `δ(H)` over subgraphs is attained on
induced subgraphs, so `col` maximizes over nonempty vertex sets `S` the least degree inside `S`.
-/

namespace OMA.S_mo_199128

/-- `L` is a linear hypergraph on `Fin m`. -/
def IsLinear {m : ℕ} (L : Finset (Finset (Fin m))) : Prop :=
  (∀ e ∈ L, 2 ≤ e.card) ∧ ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- The graph `G_π`: vertices are the edges of `L`, adjacent when distinct and intersecting. -/
def interGraph {m : ℕ} (L : Finset (Finset (Fin m))) : SimpleGraph L :=
  SimpleGraph.fromRel fun e₁ e₂ => ((e₁ : Finset (Fin m)) ∩ e₂).Nonempty

/-- The linear intersection number `ℓ(G)`. -/
noncomputable def ell {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ L : Finset (Finset (Fin m)), IsLinear L ∧ Nonempty (G ≃g interGraph L)}

open Classical in
/-- The coloring number `col(G) = max {δ(H) : H ⊆ G} + 1`. -/
noncomputable def col {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {d : ℕ | ∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S, d ≤ (S.filter (G.Adj v)).card} + 1

theorem main :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), 1 ≤ n ∧ ell G < col G := by
  sorry

end OMA.S_mo_199128
