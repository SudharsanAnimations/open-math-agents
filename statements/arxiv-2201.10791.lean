import Mathlib

/-!
# Digraph analogue of the Nine Dragon Tree Conjecture (Gao and Yang)

Source: https://arxiv.org/abs/2201.10791
Credit: Sudharsan Rajendiran

Conjecture 1.6 of H. Gao and D. Yang, Digraph analogues for the Nine Dragon Tree Conjecture
(arXiv 2201.10791, 2022): for positive integers `k` and `d`, if `D` is a digraph with fractional
arboricity `γ(D) ≤ k + (d - k)/(d + 1)` and maximum in-degree `Δ⁻(D) ≤ k + 1`, then `D` decomposes
into `k + 1` branchings `B₁, ..., B_{k+1}` with `Δ⁺(B_{k+1}) ≤ d`. The authors prove it for `d ≤ k`.

Conventions (following the paper, digraphs may have multiple arcs but no loops):
* a digraph on the vertex set `Fin n` with `m` arcs is given by tail and head maps
  `tl hd : Fin m → Fin n` with `tl a ≠ hd a` for every arc `a`;
* `γ(D) = max_{H ⊆ D, |V(H)| > 1} |A(H)| / (|V(H)| - 1)` is computed on the underlying multigraph,
  so `γ(D) ≤ c` means that every vertex set `S` with `|S| ≥ 2` spans at most `c (|S| - 1)` arcs
  (arcs with both ends in `S`);
* a decomposition into `k + 1` subdigraphs is a colouring `col : Fin m → Fin (k + 1)` of the arcs,
  the last colour `Fin.last k` playing the role of `B_{k+1}`;
* a branching (a spanning subdigraph each component of which is an arborescence) is an arc set in
  which every vertex has in-degree at most `1` and whose underlying multigraph is a forest; the
  forest condition is expressed as: every nonempty vertex set `S` spans at most `|S| - 1` arcs
  of the set (this excludes cycles, including pairs of parallel or antiparallel arcs).
-/

namespace OMA.S_arxiv_2201_10791

/-- The arcs of `A` with both ends in the vertex set `S`. -/
def spanned {n m : ℕ} (tl hd : Fin m → Fin n) (A : Finset (Fin m)) (S : Finset (Fin n)) :
    Finset (Fin m) :=
  A.filter fun a => tl a ∈ S ∧ hd a ∈ S

/-- The arc set `A` forms a branching: in-degree at most one everywhere and the underlying
multigraph is a forest (every nonempty vertex set spans fewer arcs than it has vertices). -/
def IsBranching {n m : ℕ} (tl hd : Fin m → Fin n) (A : Finset (Fin m)) : Prop :=
  (∀ v : Fin n, (A.filter fun a => hd a = v).card ≤ 1) ∧
    ∀ S : Finset (Fin n), S.Nonempty → (spanned tl hd A S).card + 1 ≤ S.card

theorem main :
    ∀ (k d n m : ℕ) (tl hd : Fin m → Fin n), 0 < k → 0 < d →
      (∀ a, tl a ≠ hd a) →
      (∀ v : Fin n, (Finset.univ.filter fun a => hd a = v).card ≤ k + 1) →
      (∀ S : Finset (Fin n), 2 ≤ S.card →
        ((spanned tl hd Finset.univ S).card : ℚ) ≤
          ((k : ℚ) + ((d : ℚ) - k) / ((d : ℚ) + 1)) * ((S.card : ℚ) - 1)) →
      ∃ col : Fin m → Fin (k + 1),
        (∀ i : Fin (k + 1), IsBranching tl hd (Finset.univ.filter fun a => col a = i)) ∧
        ∀ v : Fin n, (Finset.univ.filter fun a => col a = Fin.last k ∧ tl a = v).card ≤ d := by
  sorry

end OMA.S_arxiv_2201_10791
