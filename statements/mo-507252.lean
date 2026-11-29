import Mathlib

/-!
# Correlation inequality for volumes of faces of convex corners

Source: https://mathoverflow.net/questions/507252
Credit: Sudharsan Rajendiran

For a convex corner `K ⊆ ℝ_{≥0}^d` let `K_i = K ∩ {x_i = 0}` and `K_{ij} = K ∩ {x_i = x_j = 0}`,
with volumes taken in the obvious dimension (`d`, `d - 1`, `d - 2`). The asker (MathOverflow, 2025)
asks whether always `1/2 ≤ |K| |K_{ij}| / (|K_i| |K_j|) ≤ 2`, says they are particularly
interested in the corners `K(D) = conv {1_A : A ∈ D}` for a downset `D ⊆ 2^[d]`, and reports
verifying the inequality for these by computer search for all `d ≤ 6`. We state the inequality
for the corners `K(D)`, the case supported by the asker's evidence.

Conventions:
* `D` is a finite family of subsets of `Fin d`, closed under taking subsets, and containing every
  singleton (so that `K(D)` is full-dimensional and the denominators are nonzero; if some singleton
  `{k}` is missing then `K(D)` lies in `{x_k = 0}` and the ratio is not defined).
* The volume of the face where the coordinates in `Z` vanish is the Lebesgue measure (on the
  remaining coordinates `{k // k ∉ Z} → ℝ`) of the points whose extension by zero lies in `K`.
  For `Z = ∅` this is the volume of `K`; when no coordinates remain (as for
  `K_{ij}` with `d = 2`) the volume of the single point is `1`.
* `i ≠ j` are two coordinates.
-/

namespace OMA.S_mo_507252

open MeasureTheory Classical

/-- The convex corner `K(D)`, the convex hull of the indicator vectors of the sets in `D`. -/
noncomputable def corner {d : ℕ} (D : Finset (Finset (Fin d))) : Set (Fin d → ℝ) :=
  convexHull ℝ {x | ∃ A ∈ D, x = fun k => if k ∈ A then (1 : ℝ) else 0}

/-- Volume of the face of `K` on which the coordinates in `Z` vanish, measured in the
remaining coordinates. -/
noncomputable def faceVol {d : ℕ} (K : Set (Fin d → ℝ)) (Z : Finset (Fin d)) : ℝ :=
  (volume {y : {k : Fin d // k ∉ Z} → ℝ |
    (fun k => if h : k ∈ Z then (0 : ℝ) else y ⟨k, h⟩) ∈ K}).toReal

theorem main :
    ∀ (d : ℕ) (D : Finset (Finset (Fin d))),
      (∀ A ∈ D, ∀ B : Finset (Fin d), B ⊆ A → B ∈ D) →
      (∀ k : Fin d, ({k} : Finset (Fin d)) ∈ D) →
      ∀ i j : Fin d, i ≠ j →
        (1 / 2 : ℝ) ≤ faceVol (corner D) ∅ * faceVol (corner D) {i, j} /
            (faceVol (corner D) {i} * faceVol (corner D) {j}) ∧
          faceVol (corner D) ∅ * faceVol (corner D) {i, j} /
            (faceVol (corner D) {i} * faceVol (corner D) {j}) ≤ 2 := by
  sorry

end OMA.S_mo_507252
