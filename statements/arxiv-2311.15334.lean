import Mathlib

/-!
# arXiv 2311.15334: almost every positive integer is the number of independent sets of a tree

Source: https://arxiv.org/abs/2311.15334
Credit: Sudharsan Rajendiran

The number of independent sets in bipartite graphs and benzenoids. For a graph `G`, `i(G)` is the
number of independent sets of `G` (the Merrifield-Simmons index, or Fibonacci number, of `G`).
The paper studies the conjecture that all but finitely many positive integers are equal to `i(T)`
for some tree `T`.

Conventions: a tree is a `SimpleGraph (Fin k)` with `SimpleGraph.IsTree` (so `k ≥ 1`); an
independent set is a finite vertex set containing no edge, the empty set included (as usual for
the Merrifield-Simmons index). The claim is that the set of positive integers that are not of the
form `i(T)` is finite.
-/

namespace OMA.S_arxiv_2311_15334

/-- `i(G)`: the number of independent sets (vertex sets containing no edge, including the empty
set) of a graph on `Fin k`. -/
def numIndep {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun s : Finset (Fin k) => ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y).card

/-- `m` is the number of independent sets of some tree. -/
def IsTreeValue (m : ℕ) : Prop :=
  ∃ (k : ℕ) (T : SimpleGraph (Fin k)) (_ : DecidableRel T.Adj), T.IsTree ∧ numIndep T = m

theorem main : {m : ℕ | 0 < m ∧ ¬ IsTreeValue m}.Finite := by
  sorry

end OMA.S_arxiv_2311_15334
