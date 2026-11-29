import Mathlib

/-!
# OEIS A274260: forbidden residues of the greedy prime offset sequence

Source: https://oeis.org/A274260
Credit: Sudharsan Rajendiran

The greedy prime offset sequence A135311 (offset 1) has `b(1) = 0`, and for `n > 1`, `b(n)` is the
smallest number `> b(n-1)` such that for every prime `p` the set `{b(i) mod p : 1 ≤ i ≤ n}` has at
most `p - 1` elements. Thus for every prime `p` at least one residue modulo `p` never occurs among
the terms; A274260(n) is this forbidden residue for the `n`-th prime. The entry conjectures that
every prime has a unique forbidden residue. We state: for every prime `p` there is exactly one
`r < p` such that no term `b(n)`, `n ≥ 1`, is congruent to `r` modulo `p`.

Conventions: the terms are kept as a list, newest first (`terms k` holds `b(1), ..., b(k+1)`);
`b 0 = 0` is a placeholder outside the offset and is excluded by `1 ≤ n`.
-/

namespace OMA.S_oeis_a274260

/-- The term following the earlier terms `l` (listed newest first): the least `m` exceeding the
latest term such that, for every prime `p`, the residues modulo `p` of `m` and the terms of `l`
take at most `p - 1` values. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | l.headD 0 < m ∧
    ∀ p : ℕ, p.Prime → ((m :: l).map (fun x => x % p)).toFinset.card ≤ p - 1}

/-- The first `k + 1` terms of A135311, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A135311(n) for `n ≥ 1` (`b 0 = 0` is a placeholder outside the offset). -/
noncomputable def b (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).reverse.getD (n - 1) 0

theorem main :
    ∀ p : ℕ, p.Prime → ∃! r : ℕ, r < p ∧ ∀ n : ℕ, 1 ≤ n → b n % p ≠ r := by
  sorry

end OMA.S_oeis_a274260
