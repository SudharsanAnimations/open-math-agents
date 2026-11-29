import Mathlib

/-!
# OEIS A390367: final prime of the base-n single-digit-edit prime sequence

Source: https://oeis.org/A390367
Credit: Sudharsan Rajendiran

For a base `n ≥ 2`, start from the prime 2 and repeatedly pass to the smallest prime not yet used
that can be obtained from the base-`n` representation of the current prime by removing, changing
or adding a single digit (from `0` to `n - 1`) anywhere; leading zeros are removed. A390367(n) is
the final prime when this sequence terminates (and `-1` otherwise). The entry conjectures that the
sequence of primes in base `n` terminates for all `n`; we state this for every base `n ≥ 2`
(the offset of the entry is 2).

Conventions: digit lists are `Nat.digits n m` (least significant first), so evaluating an edited
list with `Nat.ofDigits` removes leading zeros automatically. `tab n k` is the list of primes used
after `k` steps (stopping once no new prime is reachable); the sequence terminates when the set of
reachable unused primes from the last prime is empty.
-/

namespace OMA.S_oeis_a390367

/-- `p` is obtained from `m` in base `b` by removing, changing or adding one digit `d < b`. -/
def IsNbr (b m p : ℕ) : Prop :=
  (∃ i < (Nat.digits b m).length,
      p = Nat.ofDigits b ((Nat.digits b m).take i ++ (Nat.digits b m).drop (i + 1))) ∨
  (∃ i < (Nat.digits b m).length, ∃ d < b,
      p = Nat.ofDigits b ((Nat.digits b m).take i ++ d :: (Nat.digits b m).drop (i + 1))) ∨
  (∃ i ≤ (Nat.digits b m).length, ∃ d < b,
      p = Nat.ofDigits b ((Nat.digits b m).take i ++ d :: (Nat.digits b m).drop i))

/-- The unused primes reachable in one edit from the last prime of the list `l`. -/
def cand (b : ℕ) (l : List ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ p ∉ l ∧ IsNbr b (l.getLastD 2) p}

open Classical in
/-- The primes used after `k` steps in base `b`, starting from `[2]`. -/
noncomputable def tab (b : ℕ) : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => if (cand b (tab b k)).Nonempty then tab b k ++ [sInf (cand b (tab b k))] else tab b k

/-- The conjecture: for every base `n ≥ 2` the sequence terminates. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, cand n (tab n k) = ∅ := by
  sorry

end OMA.S_oeis_a390367
