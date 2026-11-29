import Mathlib

/-!
# Symmetric fractional matchings in tripartite hypergraphs force an X-perfect matching

Source: https://mathoverflow.net/questions/365064
Credit: Sudharsan Rajendiran

The asker (who proves the case n = 2 and wants to prove the general statement) asks for:
Wanted-Theorem 1. Let H be a 3-partite hypergraph with parts X, Y, Z, where |X| = |Y| = n and
|Z| ≥ 2n - 1. If H admits a symmetric fractional matching with w_X = w_Y = 1, then H admits
an X-perfect matching.

Formalisation conventions.
* X = Fin n, Y = Fin n, Z = Fin m, and the hyperedges form a finset `E` of triples (x, y, z).
* A fractional matching is a weight `w : Fin n × Fin n × Fin m → ℝ`, nonnegative, summed over
  the edges of `E`. Symmetric with w_X = w_Y = 1 means: the total weight at every vertex of X and
  of Y is 1, and the total weight at every vertex of Z is a common value `c ≤ 1`
  (necessarily c = n / m).
* An X-perfect matching is a choice of an edge (x, g x, h x) of `E` for every x in X with
  `g` and `h` injective (so the chosen edges are pairwise disjoint).
-/

namespace OMA.S_mo_365064

/-- `w` is a symmetric fractional matching of `E` with weight 1 at every vertex of X and of Y. -/
def IsSymFracMatching (n m : ℕ) (E : Finset (Fin n × Fin n × Fin m))
    (w : Fin n × Fin n × Fin m → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧
  (∀ x : Fin n, (∑ e ∈ E.filter (fun e => e.1 = x), w e) = 1) ∧
  (∀ y : Fin n, (∑ e ∈ E.filter (fun e => e.2.1 = y), w e) = 1) ∧
  ∃ c : ℝ, c ≤ 1 ∧ ∀ z : Fin m, (∑ e ∈ E.filter (fun e => e.2.2 = z), w e) = c

/-- `E` has an X-perfect matching. -/
def HasXPerfectMatching (n m : ℕ) (E : Finset (Fin n × Fin n × Fin m)) : Prop :=
  ∃ (g : Fin n → Fin n) (h : Fin n → Fin m),
    Function.Injective g ∧ Function.Injective h ∧ ∀ x, (x, g x, h x) ∈ E

theorem main :
    ∀ (n m : ℕ) (E : Finset (Fin n × Fin n × Fin m)) (w : Fin n × Fin n × Fin m → ℝ),
      2 * n ≤ m + 1 → IsSymFracMatching n m E w → HasXPerfectMatching n m E := by
  sorry

end OMA.S_mo_365064
