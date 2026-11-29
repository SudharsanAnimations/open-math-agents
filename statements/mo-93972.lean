import Mathlib

/-!
# A balanced 2-colouring of 8-element blocks against sets of size at most 9

Source: https://mathoverflow.net/questions/93972
Credit: Sudharsan Rajendiran

The vertex set is partitioned into blocks `V_1, ..., V_l` of size `8`, and `S_1, ..., S_r` are sets
of size at most `9` such that each `S_i` meets each block `V_j` in at most one vertex and each vertex
lies in at most two of the sets `S_i`. We split every block `V_j` into two halves `A_j`, `B_j` of
size `4`, and put `A = ⋃ A_j`, `B = ⋃ B_j`. The question asks whether one can always choose the
split so that no `S_i` has at least four vertices in `A` and at least four vertices in `B`, i.e. each
`S_i` has at most three vertices in `A` or at most three vertices in `B`. We state that this is
always possible.

Conventions: vertices are `Fin l × Fin 8`, the block `V_j` being `{j} × Fin 8`; the sets are a
family `S : Fin r → Finset (Fin l × Fin 8)` (a vertex lying in `S_i` for two indices counts twice).
The half `A` is a finset meeting every block in exactly `4` vertices and `B` is its complement, so
the number of vertices of `S i` in `B` is `(S i \ A).card`.
-/

namespace OMA.S_mo_93972

theorem main :
    ∀ (l r : ℕ) (S : Fin r → Finset (Fin l × Fin 8)),
      (∀ i, (S i).card ≤ 9) →
      (∀ i j, ((S i).filter fun v => v.1 = j).card ≤ 1) →
      (∀ v, (Finset.univ.filter fun i => v ∈ S i).card ≤ 2) →
      ∃ A : Finset (Fin l × Fin 8), (∀ j, (A.filter fun v => v.1 = j).card = 4) ∧
        ∀ i, (S i ∩ A).card ≤ 3 ∨ (S i \ A).card ≤ 3 := by
  sorry

end OMA.S_mo_93972
