import OMAStatements.S_oeis_a143727
import Mathlib

/-! Proof for OEIS A143727: `n - 8` prime forces `n ≥ 10`; if `3 ∤ n` then `3` divides `n + 2` or `n - 2`, and if `5 ∤ n` then
`5` divides one of `n ± 2`, `n ± 4`; each of these is a prime larger than that divisor, a contradiction.
Credit: Sudharsan Rajendiran -/

namespace OMA.P143727

lemma no_div {p d : ℕ} (hp : p.Prime) (hd : d ∣ p) (h1 : 1 < d) (hlt : d < p) : False := by
  rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega

end OMA.P143727

theorem OMA.solution : type_of% @OMA.S_oeis_a143727.main := by
  rintro n ⟨h1, h2, h3, h4, h5, h6⟩
  have h10 : 10 ≤ n := by have := h5.two_le; omega
  have h3d : n % 3 = 0 := by
    by_contra hc
    rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h
    · exact OMA.P143727.no_div h2 (show 3 ∣ n + 2 by omega) (by norm_num) (by omega)
    · exact OMA.P143727.no_div h1 (show 3 ∣ n - 2 by omega) (by norm_num) (by omega)
  have h5d : n % 5 = 0 := by
    by_contra hc
    rcases (show n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 by omega) with h | h | h | h
    · exact OMA.P143727.no_div h4 (show 5 ∣ n + 4 by omega) (by norm_num) (by omega)
    · exact OMA.P143727.no_div h1 (show 5 ∣ n - 2 by omega) (by norm_num) (by omega)
    · exact OMA.P143727.no_div h2 (show 5 ∣ n + 2 by omega) (by norm_num) (by omega)
    · exact OMA.P143727.no_div h3 (show 5 ∣ n - 4 by omega) (by norm_num) (by omega)
  omega
