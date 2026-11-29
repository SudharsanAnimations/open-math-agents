import Mathlib

/-!
# OEIS A321168: Maximum number of squarefree conjugates of a ternary word of length n

Source: https://oeis.org/A321168
Credit: Sudharsan Rajendiran

A321168(n) (offset 1) is the maximum, over all ternary words `w` of length `n`, of the number of
conjugates (cyclic shifts) of `w` that are squarefree, i.e. contain no nonempty block of the form
`XX`. Michael S. Branicky conjectured (Jul 21 2021) that `a(n) = n` for `n >= 18`; James Rayman
noted (Feb 14 2023) that this follows from work of Clokie et al. We state this conjecture.

Conventions: a ternary word of length `n` is `w : Fin n → Fin 3`. Its conjugates are the `n` cyclic
shifts `i ↦ w ((i + k) mod n)` for `k : Fin n`, counted by shift amount `k`. (A word that is a proper
power has no squarefree conjugate, and a squarefree word has `n` distinct conjugates, so counting
shift amounts agrees with counting distinct conjugates whenever the count is positive.)
A word `f` of length `n` (read as positions `0, ..., n - 1`) is squarefree when there is no
`i` and `l > 0` with `i + 2l ≤ n` and `f (i + j) = f (i + l + j)` for all `j < l`.
-/

namespace OMA.S_oeis_a321168

/-- A word of length `n`, given by its letters at positions `0, ..., n - 1`, is squarefree:
it contains no factor of the form `XX` with `X` nonempty. -/
abbrev SquareFree (n : ℕ) (f : ℕ → Fin 3) : Prop :=
  ∀ i < n, ∀ l < n, 0 < l → i + 2 * l ≤ n → ∃ j < l, f (i + j) ≠ f (i + l + j)

/-- The number of cyclic shifts `k : Fin n` of the ternary word `w` that are squarefree. -/
def numSquareFreeConj (n : ℕ) (w : Fin n → Fin 3) : ℕ :=
  (Finset.univ.filter fun k : Fin n =>
    SquareFree n (fun i => w ⟨(i + k) % n, Nat.mod_lt _ (Fin.pos k)⟩)).card

/-- A321168(n): the maximum number of squarefree conjugates of a ternary word of length `n`. -/
def a (n : ℕ) : ℕ :=
  Finset.univ.sup fun w : Fin n → Fin 3 => numSquareFreeConj n w

/-- Branicky's conjecture: `a(n) = n` for all `n >= 18`. -/
theorem main : ∀ n : ℕ, 18 ≤ n → a n = n := by
  sorry

end OMA.S_oeis_a321168
