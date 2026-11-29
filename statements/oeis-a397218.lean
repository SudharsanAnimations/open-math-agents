import Mathlib

/-!
# OEIS A397218: an EKG-like Pascal triangle starting with 1

Source: https://oeis.org/A397218
Credit: Sudharsan Rajendiran

A397218 is essentially the same as A397219, except that an initial 1 is inserted and the definition
is modified accordingly. A397219 is the triangle [T(n,k), n >= 0, 0 <= k <= n], read by rows, filled
left to right and top to bottom, each entry being the smallest number not yet used that has a common
factor (gcd > 1) with each earlier adjacent entry: T(n,0) is adjacent to T(n-1,0); for
1 <= k <= n-1, T(n,k) is adjacent to T(n-1,k-1), T(n-1,k) and T(n,k-1); and T(n,n) is adjacent to
T(n-1,n-1) and T(n,n-1). Here T(0,0) = 1. The entry records the conjecture that this is a
permutation of the positive integers. We state it as: `a` maps the indices `i ≥ 1` bijectively onto
the positive integers.

Conventions: the modified definition is read as follows (this reproduces all listed terms): the
entries are positive, and the gcd condition is required only for adjacent entries different from
the initial 1 (no number shares a factor with 1), so T(1,0) = 2 and T(1,1) = 4. The offset is 1,
a(i) being the i-th entry in reading order; T(n,k) sits at 0-based position n(n+1)/2 + k of the list
`build N` of the first N entries. The smallest unused number is taken with `sInf` (such numbers
always exist, e.g. large multiples of the neighbours).
-/

namespace OMA.S_oeis_a397218

/-- The 0-based reading-order position of T(n,k). -/
def idx (n k : ℕ) : ℕ := n * (n + 1) / 2 + k

/-- The row n of the entry at 0-based position N. -/
def row (N : ℕ) : ℕ := Nat.findGreatest (fun n => n * (n + 1) / 2 ≤ N) N

/-- The column k of the entry at 0-based position N. -/
def col (N : ℕ) : ℕ := N - row N * (row N + 1) / 2

/-- The gcd condition between a candidate `m` and an adjacent entry `x`, void for `x = 1`. -/
def Ok (m x : ℕ) : Prop := x = 1 ∨ 1 < Nat.gcd m x

/-- The smallest positive number not in `l` sharing a factor with every earlier neighbour of T(n,k)
other than the initial 1, where `l` lists the earlier entries in reading order. -/
noncomputable def next (l : List ℕ) (n k : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ m ∉ l ∧
    (k < n → Ok m (l.getD (idx (n - 1) k) 0)) ∧
    (0 < k → Ok m (l.getD (idx (n - 1) (k - 1)) 0) ∧ Ok m (l.getD (idx n (k - 1)) 0))}

/-- The first N entries of the triangle in reading order. -/
noncomputable def build : ℕ → List ℕ
  | 0 => []
  | N + 1 => build N ++ [if N = 0 then 1 else next (build N) (row N) (col N)]

/-- A397218(i), the i-th entry in reading order (i >= 1). -/
noncomputable def a (i : ℕ) : ℕ := (build i).getD (i - 1) 0

theorem main : Set.BijOn a {i : ℕ | 1 ≤ i} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a397218
