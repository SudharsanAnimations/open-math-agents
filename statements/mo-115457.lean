import Mathlib

/-!
# MathOverflow 115457: Existence of (cut-based) pseudorandom graphs beating the random graph

Source: https://mathoverflow.net/questions/115457
Credit: Sudharsan Rajendiran

The asker asks whether there is a family of graphs `G = (V, E)` on `n` vertices with
`max_{S ⊆ V} |E(S, Sᶜ) - |S| |Sᶜ| / 2| ≤ o(n^{3/2})`. A random graph `G(n, 1/2)` has cut deviation
`Ω(n^{3/2})` almost surely, and the asker suggests that this may hold for every graph:
the maximal cut deviation is always `Ω(n^{3/2})`. We state this suggested direction:
there are `c > 0` and `N` such that for every `n ≥ N` and every simple graph `G` on `Fin n`
some vertex set `S` has `|E(S, Sᶜ) - |S| |Sᶜ| / 2| ≥ c n^{3/2}`. This uniform bound implies a
negative answer to the question.

Conventions: `E(S, Sᶜ)` is the number of edges with one endpoint in `S` and the other in its
complement, counted as ordered pairs `(u, v)` with `u ∈ S`, `v ∉ S` and `G.Adj u v`.
-/

namespace OMA.S_mo_115457

/-- The number of edges of `G` between `S` and its complement. -/
def cutSize {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card

/-- The deviation of the cut `(S, Sᶜ)` from half the number of pairs across it. -/
noncomputable def cutDeviation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℝ :=
  |(cutSize G S : ℝ) - (S.card : ℝ) * (Sᶜ.card : ℝ) / 2|

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ S : Finset (Fin n), c * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ cutDeviation G S := by
  sorry

end OMA.S_mo_115457
