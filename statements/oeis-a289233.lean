import Mathlib

/-!
# OEIS A289233: disjoint unit triangles in a triangular point grid

Source: https://oeis.org/A289233
Credit: Sudharsan Rajendiran

A289233(n) (n ≥ 1) is the largest number of disjoint point triples that can be chosen from an
n X n X n triangular point grid, each point triple forming a 2 X 2 X 2 triangle (three mutually
adjacent grid points). Jon E. Schoenfield (Aug 16 2017) conjectured that
`a(n) = floor((n(n+1) - floor(((n+3) mod 12)/6))/6)`. (Later comments in the entry report a
proof; we state the conjecture as given. Colin Barker's conjectured g.f. is not included.)

Conventions: the grid is `{(i, j) : i + j ≤ n - 1}` in ℕ × ℕ. The 2 X 2 X 2 triangles are the
upward triples `{(i,j), (i+1,j), (i,j+1)}` with i + j + 1 ≤ n - 1 and the downward triples
`{(i+1,j), (i,j+1), (i+1,j+1)}` with i + j + 2 ≤ n - 1. a(n) is the maximum cardinality of a
family of pairwise disjoint such triples. Divisions are floor divisions in ℕ.
-/

namespace OMA.S_oeis_a289233

/-- The 2 X 2 X 2 triangles (as point triples) of the n X n X n triangular grid. -/
def tris (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (((Finset.range n) ×ˢ (Finset.range n)).filter (fun p => p.1 + p.2 + 1 ≤ n - 1)).image
      (fun p => {(p.1, p.2), (p.1 + 1, p.2), (p.1, p.2 + 1)}) ∪
    (((Finset.range n) ×ˢ (Finset.range n)).filter (fun p => p.1 + p.2 + 2 ≤ n - 1)).image
      (fun p => {(p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)})

/-- A289233(n): the largest number of pairwise disjoint triangles from `tris n`. -/
def a (n : ℕ) : ℕ :=
  ((tris n).powerset.filter
    (fun S => ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint s t)).sup Finset.card

theorem main : ∀ n : ℕ, 1 ≤ n → a n = (n * (n + 1) - ((n + 3) % 12) / 6) / 6 := by
  sorry

end OMA.S_oeis_a289233
