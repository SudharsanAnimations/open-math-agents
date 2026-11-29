import Mathlib

/-!
# OEIS A095849: numbers j where sigma_k(j) increases to a record for all real k

Source: https://oeis.org/A095849
Credit: Sudharsan Rajendiran

A095849 lists the positive integers `j` such that, for every real `k`, `sigma_k(j) > sigma_k(m)` for
all `0 < m < j`, where `sigma_k(j)` is the sum of the `k`-th powers of the divisors of `j`.
J. Lowell conjectured (Jun 21 2008) that a number is in this sequence if and only if it is in both
A002182 (highly composite numbers: the number of divisors increases to a record) and A095848
(deeply composite numbers: `sigma_k(n)` increases to a record for all sufficiently low values of `k`).

Conventions: `sigma_k(j) = ∑_{d ∣ j} d ^ k` with the real power `Real.rpow`; a record at `j` means
strictly larger than the value at every `m` with `0 < m < j`. Highly composite uses `Nat.divisors`
cardinality; sufficiently low means: there is a real `K` such that the record holds for every `k ≤ K`.
-/

namespace OMA.S_oeis_a095849

/-- `sigma_k(j)` for a real exponent `k`: the sum of `d ^ k` over the divisors `d` of `j`. -/
noncomputable def sigmaR (k : ℝ) (j : ℕ) : ℝ :=
  ∑ d ∈ j.divisors, (d : ℝ) ^ k

/-- `sigma_k` reaches a strict record at `j`: `sigma_k(j) > sigma_k(m)` for all `0 < m < j`. -/
def IsRecordAt (k : ℝ) (j : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m < j → sigmaR k m < sigmaR k j

/-- Membership in A095849: `j > 0` and `sigma_k` has a record at `j` for every real `k`. -/
def InA095849 (j : ℕ) : Prop :=
  0 < j ∧ ∀ k : ℝ, IsRecordAt k j

/-- Membership in A002182 (highly composite numbers): `j > 0` and `j` has more divisors than
every `m` with `0 < m < j`. -/
def InA002182 (j : ℕ) : Prop :=
  0 < j ∧ ∀ m : ℕ, 0 < m → m < j → m.divisors.card < j.divisors.card

/-- Membership in A095848 (deeply composite numbers): `j > 0` and `sigma_k` has a record at `j`
for all sufficiently low real `k`. -/
def InA095848 (j : ℕ) : Prop :=
  0 < j ∧ ∃ K : ℝ, ∀ k : ℝ, k ≤ K → IsRecordAt k j

theorem main : ∀ j : ℕ, InA095849 j ↔ (InA002182 j ∧ InA095848 j) := by
  sorry

end OMA.S_oeis_a095849
