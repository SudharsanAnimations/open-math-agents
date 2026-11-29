import Mathlib

/-!
# Locally irregular 2-colorings of doubled graphs

Source: https://arxiv.org/abs/2208.08809
Credit: Sudharsan Rajendiran

A multigraph is locally irregular if adjacent vertices have distinct degrees. A locally irregular
edge coloring of a multigraph colors its edges so that every color class induces a locally
irregular submultigraph; `lir` is the least number of colors needed. For a graph `G`, the
2-multigraph `2G` is obtained by doubling every edge. Conjecture 9 of the paper (on decomposing
multigraphs into locally irregular submultigraphs, 2022): for every connected graph `G` not
isomorphic to `K_2`, `lir(2G) <= 2`.

Conventions: `G` is a finite simple graph. A red-blue coloring of `2G` is recorded by the number
`r e ∈ {0, 1, 2}` of red copies of each edge `e` of `G` (the other `2 - r e` copies are blue). The red
degree of `v` is the sum of `r` over the edges at `v`, the blue degree the sum of `2 - r`. The red
class is locally irregular iff for every edge `uv` with at least one red copy the red degrees of
`u` and `v` differ; likewise for blue. A coloring using a single color is the case where one class
is empty, so `lir(2G) <= 2` is exactly the existence of such an `r`. A connected graph is
isomorphic to `K_2` iff it has exactly two vertices.
-/

namespace OMA.S_arxiv_2208_08809

/-- Red degree of `v` under the red-copy count `r`. -/
def redDeg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w => G.Adj v w), r s(v, w)

/-- Blue degree of `v` under the red-copy count `r` (each edge has `2 - r e` blue copies). -/
def blueDeg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w => G.Adj v w), (2 - r s(v, w))

/-- `lir(2G) <= 2`: some red-blue coloring of the doubled graph has both color classes locally
irregular. -/
def LirDoubleLeTwo {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ r : Sym2 V → ℕ, (∀ e ∈ G.edgeSet, r e ≤ 2) ∧
    ∀ u v : V, G.Adj u v →
      (0 < r s(u, v) → redDeg G r u ≠ redDeg G r v) ∧
      (r s(u, v) < 2 → blueDeg G r u ≠ blueDeg G r v)

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → Fintype.card V ≠ 2 → LirDoubleLeTwo G := by
  sorry

end OMA.S_arxiv_2208_08809
