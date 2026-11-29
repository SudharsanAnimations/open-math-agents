import Mathlib

/-!
# MathOverflow 407089: On the structure of maximal Ramsey colorings

Source: https://mathoverflow.net/questions/407089
Credit: Sudharsan Rajendiran

For positive integers `a_1, ..., a_n` the multicolor Ramsey number `R(a_1, ..., a_n)` is the least
`N` such that every coloring of the edges of `K_N` with colors `1, ..., n` has some `i` and `a_i`
vertices all of whose edges have color `i`. A maximal Ramsey coloring is a coloring of `K_M`,
`M = R(a_1, ..., a_n) - 1`, with no such monochromatic clique. The question asks: with
`L = R(a_2, ..., a_n) - 1`, does every maximal Ramsey`(a_1, ..., a_n)`-coloring admit `L` vertices
none of whose edges has color `1`? We state the affirmative answer.

Conventions: colors are `Fin (n + 1)` with color `1` being `0`, and `a_2, ..., a_n` is `Fin.tail a`;
we take `n + 1 ≥ 2` colors. An edge coloring of `K_N` is `c : Sym2 (Fin N) → Fin k` (diagonal values
are irrelevant). We assume `a_i ≥ 2`: for `a_1 = 1` the claim fails trivially (`M = 0` while `L` can be
positive), and `a_i = 1` is a degenerate case of no interest. `R` is the `sInf` of the set of good `N`,
which is nonempty by Ramsey's theorem.
-/

namespace OMA.S_mo_407089

/-- The set `S` is a clique of color `i` under the coloring `c`. -/
def IsMono {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (i : Fin k) (S : Finset (Fin N)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = i

/-- Every `k`-coloring of the edges of `K_N` has a color `i` and an `a i`-clique of color `i`. -/
def Arrows {k : ℕ} (a : Fin k → ℕ) (N : ℕ) : Prop :=
  ∀ c : Sym2 (Fin N) → Fin k, ∃ i : Fin k, ∃ S : Finset (Fin N), S.card = a i ∧ IsMono c i S

/-- The multicolor Ramsey number `R(a_1, ..., a_k)`. -/
noncomputable def ramsey {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  sInf {N : ℕ | Arrows a N}

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ a : Fin (n + 1) → ℕ, (∀ i, 2 ≤ a i) →
      ∀ c : Sym2 (Fin (ramsey a - 1)) → Fin (n + 1),
        (∀ i : Fin (n + 1), ∀ S : Finset (Fin (ramsey a - 1)), S.card = a i → ¬ IsMono c i S) →
        ∃ S : Finset (Fin (ramsey a - 1)), S.card = ramsey (Fin.tail a) - 1 ∧
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) ≠ 0 := by
  sorry

end OMA.S_mo_407089
