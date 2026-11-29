import Mathlib

/-!
# OEIS A357990: a square array built from binary expansions, and excedance sets

Source: https://oeis.org/A357990
Credit: Sudharsan Rajendiran

A357990 is the square array T(n, k), n ≥ 0, k > 0, with T(0, k) = 1 and, for n > 0,
T(n, k) = R(n, k+1) - R(n, k), where R(n, k) = T(A053645(n), k) * k^(A290255(n) + 1).
Here A053645(n) = n - 2^floor(log_2 n) (delete the leading binary digit) and A290255(n) is the
number of 0's directly following the first 1 in the binary expansion of n. The entry
conjectures T(n, 1) = A329369(n) for all n ≥ 0.

A329369(n) is the number of permutations of {1, ..., m} whose excedance set (the positions i
with p(i) > i) is {m - i : 0 < i < m, b(i-1) = 1}, where b(k)...b(0) is the binary expansion
of n. We take m = (number of binary digits of n) + 1 (m = 1 for n = 0), the smallest m
allowed by the definition; this reproduces the OEIS data of A329369.

Conventions: permutations of Fin m (0-based), so the 1-based position j+1 = m - i corresponds
to 0-based j with i - 1 = m - 2 - j; bit b(i) is Nat.testBit n i. The recursion for T
terminates since A053645(n) < n for n > 0. T is integer valued.
-/

namespace OMA.S_oeis_a357990

/-- A053645(n): n minus the largest power of 2 that is at most n (0 for n = 0). -/
def g (n : ℕ) : ℕ := n - 2 ^ Nat.log 2 n

/-- A290255(n): the number of 0's directly following the first 1 in the binary expansion of n. -/
def z (n : ℕ) : ℕ := Nat.log 2 n - (if g n = 0 then 0 else Nat.log 2 (g n) + 1)

/-- The array T(n, k) of A357990 (meaningful for k > 0). -/
def T : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k =>
    T (g (n + 1)) (k + 1) * ((k : ℤ) + 1) ^ (z (n + 1) + 1) -
      T (g (n + 1)) k * (k : ℤ) ^ (z (n + 1) + 1)
decreasing_by
  all_goals exact Nat.sub_lt (Nat.succ_pos n) (Nat.two_pow_pos _)

/-- A329369(n): the number of permutations of m = (binary length of n) + 1 elements whose
excedance set is {m - i : 0 < i < m, bit i-1 of n is 1} (positions 1-based in the name;
here 0-based position j stands for j + 1). -/
def A329369 (n : ℕ) : ℕ :=
  let m := (Nat.digits 2 n).length + 1
  (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
    ∀ j : Fin m, (j.val < (σ j).val ↔ (j.val + 1 < m ∧ n.testBit (m - 2 - j.val)))).card

theorem main : ∀ n : ℕ, T n 1 = (A329369 n : ℤ) := by
  sorry

end OMA.S_oeis_a357990
