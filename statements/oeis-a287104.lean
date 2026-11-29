import Mathlib

/-!
# OEIS A287104: fixed point of the morphism 0 -> 10, 1 -> 12, 2 -> 0

Source: https://oeis.org/A287104
Credit: Sudharsan Rajendiran

A287104 is the fixed point of the morphism `sigma : 0 -> 10, 1 -> 12, 2 -> 0` (start with 0 and
repeatedly substitute). Let `u`, `v`, `w` be the sequences of positions (1-indexed) of the letters
0, 1 and 2, respectively (A287105, A287106, A287107). The OEIS entry conjectures that
for `n ≥ 2`: `u(n) - u(n-1)` is in `{2, 3, 4}`, `v(n) - v(n-1)` is in `{2, 3}`, and
`w(n) - w(n-1)` is in `{3, 4, 5}` (proofs were later given by Michel Dekking). We state all three
as a conjunction.

Conventions: `word n = sigma^n(1)`. Since `sigma(1) = 12` starts with `1`, each `word n` is a prefix
of `word (n+1)`, and the limit is the fixed point; it is the same word as the limit of `sigma^n(0)`,
because `sigma^(n+1)(0) = sigma^n(1) sigma^n(0)`. The length of `word k` is at least `k + 1`, so the
`k`-th letter `s k` (1-indexed, offset 1) is read off `word k`. Positions are
`u n = Nat.nth (fun k => 1 ≤ k ∧ s k = 0) (n - 1)` (1-indexed, `Nat.nth` is 0-indexed), etc.;
differences are taken in `ℤ`.
-/

namespace OMA.S_oeis_a287104

/-- The morphism `0 -> 10, 1 -> 12, 2 -> 0` on letters. -/
def sigma : ℕ → List ℕ
  | 0 => [1, 0]
  | 1 => [1, 2]
  | _ => [0]

/-- `word n = sigma^n(1)`, a prefix of the fixed point. -/
def word (n : ℕ) : List ℕ :=
  (fun w : List ℕ => w.flatMap sigma)^[n] [1]

/-- A287104(k) for `k ≥ 1`: the `k`-th letter (1-indexed) of the fixed point. -/
def s (k : ℕ) : ℕ :=
  (word k).getD (k - 1) 0

/-- The position (1-indexed) of the `n`-th occurrence (`n ≥ 1`) of the letter `c`. -/
noncomputable def pos (c : ℕ) (n : ℕ) : ℕ :=
  Nat.nth (fun k => 1 ≤ k ∧ s k = c) (n - 1)

/-- A287105: positions of 0. -/
noncomputable def u (n : ℕ) : ℕ := pos 0 n

/-- A287106: positions of 1. -/
noncomputable def v (n : ℕ) : ℕ := pos 1 n

/-- A287107: positions of 2. -/
noncomputable def w (n : ℕ) : ℕ := pos 2 n

theorem main :
    (∀ n : ℕ, 2 ≤ n → (u n : ℤ) - u (n - 1) ∈ ({2, 3, 4} : Finset ℤ)) ∧
      (∀ n : ℕ, 2 ≤ n → (v n : ℤ) - v (n - 1) ∈ ({2, 3} : Finset ℤ)) ∧
        (∀ n : ℕ, 2 ≤ n → (w n : ℤ) - w (n - 1) ∈ ({3, 4, 5} : Finset ℤ)) := by
  sorry

end OMA.S_oeis_a287104
