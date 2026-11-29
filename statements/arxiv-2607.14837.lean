import Mathlib

/-!
# Wang's conjecture on the D-chromatic index of planar graphs

Source: https://arxiv.org/abs/2607.14837
Credit: Sudharsan Rajendiran

A proper edge-coloring of a graph `G` is a D-coloring if every subgraph isomorphic to `K₄ - e`
is rainbow; the D-chromatic index `χ'_D(G)` is the least number of colors of a D-coloring.
Wang conjectured (as quoted in the abstract of arXiv:2607.14837) that every planar graph of
maximum degree `Δ ≥ 4` satisfies `χ'_D(G) ≤ 9` if `Δ = 4`, `χ'_D(G) ≤ 10` if `Δ = 5`, and
`χ'_D(G) ≤ 2Δ - 1` if `Δ ≥ 6`. (The paper proves the cases `Δ ≤ 5` and `Δ ≥ 33`, so the
conjecture remains open exactly for `6 ≤ Δ ≤ 32`.) We state Wang's conjecture in full.

Conventions:
* graphs are finite simple graphs on a `Fintype` vertex type;
* planarity is expressed by a straight-line embedding in `ℝ × ℝ` (by Fáry's theorem a finite
  simple graph is planar iff it has one): an injective vertex placement such that no vertex lies
  on the segment of an edge not incident to it, and two distinct edge segments meet only in
  common endpoints;
* an edge-coloring with `k` colors is a map `c : Sym2 V → Fin k` (its values on non-edges are
  irrelevant); it is proper if two distinct edges sharing a vertex get different colors;
* a (not necessarily induced) copy of `K₄ - e` is given by distinct vertices `a, b, x, y` with
  edges `ab, ax, bx, ay, by`; it is rainbow if these five edges get pairwise distinct colors;
* `χ'_D(G) ≤ k` means that a D-coloring with `k` colors exists; `Δ` is `G.maxDegree`.
-/

namespace OMA.S_arxiv_2607_14837

/-- `p` is a straight-line planar embedding of `G` in the plane `ℝ × ℝ`. -/
def IsStraightLineEmbedding {V : Type} (G : SimpleGraph V) (p : V → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
  (∀ x a b : V, G.Adj a b → x ≠ a → x ≠ b → p x ∉ segment ℝ (p a) (p b)) ∧
  (∀ a b c d : V, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    ∀ z ∈ segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d),
      z ∈ ({p a, p b} : Set (ℝ × ℝ)) ∩ {p c, p d})

/-- `G` is planar (has a straight-line embedding, equivalent to planarity by Fáry's theorem). -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ × ℝ, IsStraightLineEmbedding G p

/-- `c` is a D-coloring of `G`: a proper edge-coloring in which every copy of `K₄ - e`
(vertices `a, b, x, y`, edges `ab, ax, bx, ay, by`) is rainbow. -/
def IsDColoring {V : Type} (G : SimpleGraph V) {k : ℕ} (c : Sym2 V → Fin k) : Prop :=
  (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
  (∀ a b x y : V, x ≠ y → G.Adj a b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y →
    [c s(a, b), c s(a, x), c s(b, x), c s(a, y), c s(b, y)].Nodup)

/-- `χ'_D(G) ≤ k`: `G` has a D-coloring with `k` colors. -/
def DColorable {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Sym2 V → Fin k, IsDColoring G c

open Classical in
/-- Wang's conjecture: a finite planar graph of maximum degree `Δ` has `χ'_D(G) ≤ 9` if
`Δ = 4`, `χ'_D(G) ≤ 10` if `Δ = 5`, and `χ'_D(G) ≤ 2Δ - 1` if `Δ ≥ 6`. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
      (G.maxDegree = 4 → DColorable G 9) ∧
      (G.maxDegree = 5 → DColorable G 10) ∧
      (6 ≤ G.maxDegree → DColorable G (2 * G.maxDegree - 1)) := by
  sorry

end OMA.S_arxiv_2607_14837
