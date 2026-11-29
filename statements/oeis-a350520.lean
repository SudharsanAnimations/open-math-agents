import Mathlib

/-!
# OEIS A350520: degree-n^2 polynomials over Z/2Z of the form f(f(x))

Source: https://oeis.org/A350520
Credit: Sudharsan Rajendiran

A350520(n) (offset 0) is the number of polynomials of degree `n^2` over `ZMod 2` that can be
written as `f(f(x))` for some polynomial `f`. The entry gives the conjectures
`a(2n) = 4^n - 2^(n-1)` for `n ≥ 1` and `a(2n+1) = 2^(2n+1)` for `n ≥ 1`, and the conjecture of
Hugo Pfoertner (Jan 09 2022) that the terms starting at 3 coincide with A156232/8. Aligning the data,
the terms starting at 3 are `a(2), a(3), ...` and A156232 has offset 2, so this reads
`a(n) = A156232(n + 4) / 8` for `n ≥ 2` (it fails at `n = 1`); we state it as `8 * a(n) = A156232(n + 4)`.

Conventions: `f(f(x))` is `f.comp f`; degree `n^2` is `g.degree = n^2` (so the zero polynomial,
of degree `⊥`, is never counted, giving `a(0) = 1`). A156232(m) is the number of induced subgraphs
(vertex subsets `S`, the empty one included) of the cycle graph on `0, ..., m-1` (edges `{i, (i+1) mod m}`)
with an odd number of edges; it is used only for `m ≥ 6`.
-/

namespace OMA.S_oeis_a350520

/-- A350520(n): the number of polynomials over `ZMod 2` of degree `n^2` equal to `f.comp f`
for some polynomial `f`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {g : Polynomial (ZMod 2) |
    g.degree = ((n ^ 2 : ℕ) : WithBot ℕ) ∧ ∃ f : Polynomial (ZMod 2), g = f.comp f}

/-- A156232(m): the number of vertex subsets of the cycle graph on `0, ..., m-1` inducing an odd
number of edges `{i, (i+1) mod m}`. -/
def b (m : ℕ) : ℕ :=
  ((Finset.range m).powerset.filter fun S =>
    Odd ((Finset.range m).filter fun i => i ∈ S ∧ (i + 1) % m ∈ S).card).card

theorem main :
    (∀ n : ℕ, 1 ≤ n → a (2 * n) = 4 ^ n - 2 ^ (n - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → a (2 * n + 1) = 2 ^ (2 * n + 1)) ∧
    (∀ n : ℕ, 2 ≤ n → 8 * a n = b (n + 4)) := by
  sorry

end OMA.S_oeis_a350520
