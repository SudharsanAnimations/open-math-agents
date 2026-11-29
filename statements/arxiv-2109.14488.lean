import Mathlib

/-!
# arXiv 2109.14488: no digraphs with excess one

Source: https://arxiv.org/abs/2109.14488
Credit: Sudharsan Rajendiran

J. Tuite, The structure of digraphs with excess one. A digraph is `k`-geodetic if for any (not
necessarily distinct) vertices `u, v` there is at most one directed walk from `u` to `v` of length at
most `k`. A `k`-geodetic digraph with minimum out-degree `d` has order at least the directed Moore
bound `M(d,k) = 1 + d + ... + d^k`; the excess of such a digraph of order `M(d,k) + ε` is `ε`.
The paper conjectures that there are no digraphs with excess one for `d, k ≥ 2`, i.e. no `k`-geodetic
digraph with minimum out-degree `d` and order `M(d,k) + 1`.

Conventions: a digraph is a Mathlib `Digraph V` on a finite vertex type (no multiple arcs; a loop
would give two walks of length at most `k` from a vertex to itself, so loops are excluded by
`k`-geodeticity anyway). A walk of length `l` from `u` to `v` is a vertex sequence
`w : Fin (l + 1) → V` with `w 0 = u`, `w l = v` and an arc from each vertex to the next. The out-degree
of `v` is the number of `w` with an arc `v → w`; minimum out-degree `d` means every out-degree is
at least `d` and some vertex has out-degree exactly `d`.
-/

namespace OMA.S_arxiv_2109_14488

/-- The directed Moore bound `M(d,k) = 1 + d + d^2 + ... + d^k`. -/
def moore (d k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), d ^ i

/-- The out-degree of a vertex `v`: the number of vertices `w` with an arc `v → w`. -/
noncomputable def outDeg {V : Type} (G : Digraph V) (v : V) : ℕ := {w | G.Adj v w}.ncard

/-- The number of directed walks of length `l` from `u` to `v`. -/
noncomputable def numWalks {V : Type} (G : Digraph V) (l : ℕ) (u v : V) : ℕ :=
  {w : Fin (l + 1) → V | w 0 = u ∧ w (Fin.last l) = v ∧
    ∀ i : Fin l, G.Adj (w i.castSucc) (w i.succ)}.ncard

/-- `G` is `k`-geodetic: for all vertices `u, v` (not necessarily distinct) there is at most one
directed walk from `u` to `v` of length at most `k`. -/
def IsGeodetic {V : Type} (G : Digraph V) (k : ℕ) : Prop :=
  ∀ u v : V, ∑ l ∈ Finset.range (k + 1), numWalks G l u v ≤ 1

/-- `G` has minimum out-degree `d`. -/
def HasMinOutDeg {V : Type} (G : Digraph V) (d : ℕ) : Prop :=
  (∀ v : V, d ≤ outDeg G v) ∧ ∃ v : V, outDeg G v = d

theorem main :
    ∀ d k : ℕ, 2 ≤ d → 2 ≤ k → ∀ (V : Type) [Fintype V] (G : Digraph V),
      IsGeodetic G k → HasMinOutDeg G d → Fintype.card V ≠ moore d k + 1 := by
  sorry

end OMA.S_arxiv_2109_14488
