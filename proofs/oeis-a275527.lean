import OMAStatements.S_oeis_a275527
import Mathlib

/-! Proof for OEIS A275527: Burnside's lemma for the action of `ℤ/n × ℤ/2`. A non-trivial rotation fixes nothing; a
rotation by `k` combined with the complement fixes `σ` only if `2k = 0`, `k ≠ 0` (so `n` is even
and `k = n/2`), and then the fixed permutations are those conjugating the fixed-point-free involution
`i ↦ i + n/2` to `Fin.rev`, a coset of its centralizer, of size `2^(n/2) (n/2)! = n‼`. Hence
`a(n) · 2n = n! + [n even] n‼`.
Credit: @SudharsanAnimations -/

namespace OMA.P275527
open Equiv

variable (N : ℕ) [NeZero N]

abbrev G := Multiplicative (Fin N × ZMod 2)

def rc (c : ZMod 2) : Perm (Fin N) := if c = 0 then 1 else Fin.revPerm

omit [NeZero N] in
lemma rev_mul_rev : (Fin.revPerm : Perm (Fin N)) * Fin.revPerm = 1 := by
  ext i; simp

lemma zmod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

lemma rc_mul (c c' : ZMod 2) : rc N (c + c') = rc N c * rc N c' := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases c' with rfl | rfl <;>
    simp [rc, h11, h1, rev_mul_rev]

def fn (g : G N) (σ : Perm (Fin N)) : Perm (Fin N) :=
  rc N (Multiplicative.toAdd g).2 * σ * Equiv.addRight (Multiplicative.toAdd g).1

instance act : MulAction (G N) (Perm (Fin N)) where
  smul := fn N
  one_smul σ := by
    ext i; simp [fn, rc, HSMul.hSMul]
  mul_smul g h σ := by
    show fn N (g * h) σ = fn N g (fn N h σ)
    simp only [fn, toAdd_mul, Prod.fst_add, Prod.snd_add, rc_mul]
    ext i
    simp only [Perm.mul_apply, Equiv.coe_addRight, add_assoc]

lemma smul_apply (k : Fin N) (c : ZMod 2) (σ : Perm (Fin N)) (i : Fin N) :
    ((Multiplicative.ofAdd (k, c) : G N) • σ) i = rc N c (σ (i + k)) := rfl


open Classical in
lemma equiv_iff (σ τ : Perm (Fin N)) :
    OMA.S_oeis_a275527.Equivalent σ τ ↔ τ ∈ MulAction.orbit (G N) σ := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, c, h⟩
    refine ⟨Multiplicative.ofAdd (k, if c then 1 else 0), ?_⟩
    ext i
    rw [smul_apply, h i]
    cases c <;> simp [rc]
  · rintro ⟨g, rfl⟩
    obtain ⟨⟨k, c⟩, rfl⟩ : ∃ x, g = Multiplicative.ofAdd x := ⟨Multiplicative.toAdd g, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · exact ⟨k, false, fun i => by rw [smul_apply]; simp [rc]⟩
    · exact ⟨k, true, fun i => by rw [smul_apply]; simp [rc]⟩

open Classical in
lemma a_eq : OMA.S_oeis_a275527.a N =
    Fintype.card (MulAction.orbitRel.Quotient (G N) (Perm (Fin N))) := by
  unfold OMA.S_oeis_a275527.a
  have hf : (fun σ : Perm (Fin N) => Finset.univ.filter (fun τ => OMA.S_oeis_a275527.Equivalent σ τ))
      = fun σ => (MulAction.orbit (G N) σ).toFinset := by
    funext σ; ext τ; simp [equiv_iff]
  rw [hf]
  let F : MulAction.orbitRel.Quotient (G N) (Perm (Fin N)) → Finset (Perm (Fin N)) :=
    Quotient.lift (fun σ => (MulAction.orbit (G N) σ).toFinset) (fun a b hab => by
      have hab' : a ∈ MulAction.orbit (G N) b := hab
      simp only [MulAction.orbit_eq_iff.2 hab'])
  have hF : Function.Injective F := by
    intro x y hxy
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    apply Quotient.sound
    show _ ∈ MulAction.orbit (G N) _
    rw [← MulAction.orbit_eq_iff]
    exact Set.toFinset_inj.1 hxy
  have : (Finset.univ.image fun σ : Perm (Fin N) => (MulAction.orbit (G N) σ).toFinset) =
      Finset.univ.image F := by
    ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩; exact ⟨Quotient.mk _ σ, rfl⟩
    · rintro ⟨x, rfl⟩
      induction x using Quotient.inductionOn with
      | h σ => exact ⟨σ, rfl⟩
  rw [this, Finset.card_image_of_injective _ hF, Finset.card_univ]


omit [NeZero N] in
lemma rev_ne_self (hN : Even N) (v : Fin N) : Fin.rev v ≠ v := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_rev] at this
  obtain ⟨j, hj⟩ := hN
  have := v.isLt
  omega

lemma addRight_sq (k : Fin N) (hk : k + k = 0) :
    (Equiv.addRight k : Perm (Fin N)) * Equiv.addRight k = 1 := by
  ext i; simp [add_assoc, hk]

lemma cycleType_inv {g : Perm (Fin N)} (hg2 : g * g = 1) (hg1 : g ≠ 1) (hfix : ∀ i, g i ≠ i) :
    g.cycleType = Multiset.replicate (N / 2) 2 := by
  have ho : orderOf g = 2 := orderOf_eq_prime (by rw [pow_two]; exact hg2) hg1
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (σ := g) (by rw [ho]; exact Nat.prime_two)
  have hs := Equiv.Perm.sum_cycleType g
  have : g.support = Finset.univ := by
    ext i; simp [Equiv.Perm.mem_support, hfix i]
  rw [this, Finset.card_univ, Fintype.card_fin, hn, ho, Multiset.sum_replicate, smul_eq_mul] at hs
  rw [hn, ho, show N / 2 = n + 1 by omega]

open Nat in
lemma card_centralizer_inv {g : Perm (Fin N)} (hN : Even N) (hct : g.cycleType = Multiset.replicate (N / 2) 2) :
    Nat.card (Subgroup.centralizer {g}) = N‼ := by
  rw [Equiv.Perm.nat_card_centralizer, hct, Multiset.sum_replicate, Multiset.prod_replicate,
    Fintype.card_fin]
  obtain ⟨h, rfl⟩ : ∃ h, N = 2 * h := ⟨N / 2, by obtain ⟨j, hj⟩ := hN; omega⟩
  have hh : h ≠ 0 := by rintro rfl; exact NeZero.ne (0 : ℕ) rfl
  have htf : (Multiset.replicate (2 * h / 2) 2).toFinset = {2} := by
    ext x
    rw [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun hx => ⟨by omega, hx⟩⟩
  rw [htf, Finset.prod_singleton, Multiset.count_replicate_self, Nat.doubleFactorial_two_mul,
    show 2 * h / 2 = h by omega, smul_eq_mul, show 2 * h - h * 2 = 0 by omega]
  simp


open Classical in
/-- number of permutations fixed by `g`. -/
noncomputable def fixCount (g : G N) : ℕ := (Finset.univ.filter (fun σ : Perm (Fin N) => g • σ = σ)).card

lemma smul_eq (k : Fin N) (c : ZMod 2) (σ : Perm (Fin N)) :
    (Multiplicative.ofAdd (k, c) : G N) • σ = rc N c * σ * Equiv.addRight k := rfl

open Classical Nat in
lemma fix_c0 (k : Fin N) : fixCount N (Multiplicative.ofAdd (k, 0)) = if k = 0 then N ! else 0 := by
  unfold fixCount
  simp only [smul_eq, rc, if_pos, one_mul]
  split_ifs with hk
  · subst hk
    have : (Equiv.addRight (0 : Fin N)) = 1 := by ext i; simp
    simp [this, Finset.card_univ, Fintype.card_perm]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ h
    have h0 := congrArg (fun τ : Perm (Fin N) => τ 0) h
    simp only [Perm.mul_apply, Equiv.coe_addRight, zero_add] at h0
    exact hk (by simpa using σ.injective h0)

lemma rc_one : rc N 1 = Fin.revPerm := by simp [rc]

lemma fixed_iff (k : Fin N) (σ : Perm (Fin N)) :
    (Multiplicative.ofAdd (k, (1 : ZMod 2)) : G N) • σ = σ ↔ ∀ i, Fin.rev (σ (i + k)) = σ i := by
  rw [smul_eq, rc_one, Equiv.ext_iff]
  simp [Perm.mul_apply]

lemma fixed_imp (hN : 2 ≤ N) (k : Fin N) (σ : Perm (Fin N))
    (h : ∀ i, Fin.rev (σ (i + k)) = σ i) : k + k = 0 ∧ k ≠ 0 := by
  constructor
  · have e : ∀ i, σ (i + k + k) = σ i := fun i => by
      have h1 := h (i + k)
      have h2 := h i
      apply Fin.rev_injective
      rw [h1, ← h2, Fin.rev_rev]
    have := σ.injective (e 0)
    simpa [add_assoc] using this
  · rintro rfl
    have h0 := h 0
    have h1 := h ⟨1, by omega⟩
    simp only [add_zero] at h0 h1
    have a0 := congrArg Fin.val h0
    have a1 := congrArg Fin.val h1
    rw [Fin.val_rev] at a0 a1
    have : σ 0 = σ ⟨1, by omega⟩ := Fin.ext (by have := (σ 0).isLt; have := (σ ⟨1, by omega⟩).isLt; omega)
    have := σ.injective this
    simp [Fin.ext_iff] at this


open Classical in
lemma fix_c1_none (hN : 2 ≤ N) (k : Fin N) (h : ¬ (k + k = 0 ∧ k ≠ 0)) :
    fixCount N (Multiplicative.ofAdd (k, 1)) = 0 := by
  unfold fixCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hσ
  exact h (fixed_imp N hN k σ ((fixed_iff N k σ).1 hσ))

lemma even_of (k : Fin N) (hk : k + k = 0) (hk0 : k ≠ 0) : k.val + k.val = N := by
  have h1 := congrArg Fin.val hk
  rw [Fin.val_add, Fin.val_zero] at h1
  have h2 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
  have := k.isLt
  have h3 : (k.val + k.val) % N = 0 := h1
  rcases Nat.lt_or_ge (k.val + k.val) N with h | h
  · rw [Nat.mod_eq_of_lt h] at h3; omega
  · have h4 : (k.val + k.val) % N = k.val + k.val - N := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega

open Classical Nat in
lemma fix_c1 (_hN : 2 ≤ N) (k : Fin N) (hk : k + k = 0) (hk0 : k ≠ 0) :
    fixCount N (Multiplicative.ofAdd (k, 1)) = N‼ := by
  have hev : Even N := ⟨k.val, (even_of N k hk hk0).symm⟩
  set A : Perm (Fin N) := Equiv.addRight k with hA
  set R : Perm (Fin N) := Fin.revPerm with hR
  have hAA : A * A = 1 := addRight_sq N k hk
  have hRR : R * R = 1 := rev_mul_rev N
  have hA1 : A ≠ 1 := by
    intro h; apply hk0
    have := congrArg (fun τ : Perm (Fin N) => τ 0) h
    simpa [hA] using this
  have hR1 : R ≠ 1 := by
    intro h
    have := congrArg (fun τ : Perm (Fin N) => τ 0) h
    exact rev_ne_self N hev 0 (by simpa [hR] using this)
  have hAf : ∀ i, A i ≠ i := fun i h => hk0 (by simpa [hA] using h)
  have hRf : ∀ i, R i ≠ i := fun i => rev_ne_self N hev i
  have hctA := cycleType_inv N hAA hA1 hAf
  have hconj : IsConj A R := Equiv.Perm.isConj_iff_cycleType_eq.2
    (by rw [hctA, cycleType_inv N hRR hR1 hRf])
  obtain ⟨σ0, hc⟩ := isConj_iff.1 hconj
  unfold fixCount
  have hset : Finset.univ.filter (fun σ : Perm (Fin N) => (Multiplicative.ofAdd (k, (1 : ZMod 2)) : G N) • σ = σ) =
      (Subgroup.centralizer {A} : Set (Perm (Fin N))).toFinset.image (fun z => σ0 * z) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Set.mem_toFinset,
      SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, smul_eq, rc_one]
    rw [← hR]
    constructor
    · intro hfix
      refine ⟨σ0⁻¹ * σ, ?_, by simp⟩
      have e : A * (σ0⁻¹ * σ) * A = σ0⁻¹ * σ := by
        calc A * (σ0⁻¹ * σ) * A = σ0⁻¹ * (σ0 * A * σ0⁻¹ * σ * A) := by simp [mul_assoc]
          _ = σ0⁻¹ * σ := by rw [hc, hfix]
      calc σ0⁻¹ * σ * A = (A * (σ0⁻¹ * σ) * A) * A := by rw [e]
        _ = A * (σ0⁻¹ * σ) * (A * A) := by simp [mul_assoc]
        _ = A * (σ0⁻¹ * σ) := by rw [hAA, mul_one]
    · rintro ⟨z, hz, rfl⟩
      calc R * (σ0 * z) * A = σ0 * (z * A) * A := by
            rw [← hc, hz]; simp [mul_assoc]
        _ = σ0 * z * (A * A) := by simp [mul_assoc]
        _ = σ0 * z := by rw [hAA, mul_one]
  rw [hset, Finset.card_image_of_injective _ (mul_right_injective σ0), ← Nat.card_eq_card_toFinset]
  exact card_centralizer_inv N hev hctA


open Classical in
lemma card_special : (Finset.univ.filter (fun k : Fin N => k + k = 0 ∧ k ≠ 0)).card =
    if Even N then 1 else 0 := by
  split_ifs with hev
  · obtain ⟨h, hh⟩ := hev
    have hlt : h < N := by have := NeZero.ne N; omega
    rw [Finset.card_eq_one]
    refine ⟨⟨h, hlt⟩, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hk0⟩
      have := even_of N k hk hk0
      exact Fin.ext (by simp; omega)
    · rintro rfl
      refine ⟨Fin.ext ?_, fun h0 => ?_⟩
      · rw [Fin.val_add]; simp; rw [← hh, Nat.mod_self]
      · have := congrArg Fin.val h0; simp at this; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro k - ⟨hk, hk0⟩
    exact hev ⟨k.val, (even_of N k hk hk0).symm⟩

open Classical Nat in
lemma burnside (hN : 2 ≤ N) :
    Fintype.card (MulAction.orbitRel.Quotient (G N) (Perm (Fin N))) * (N * 2) =
      N ! + if Even N then N‼ else 0 := by
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G N) (Perm (Fin N))
  have hG : Fintype.card (G N) = N * 2 := by
    simp [Fintype.card_prod, ZMod.card]
  have hfix : ∀ g : G N, Fintype.card (MulAction.fixedBy (Perm (Fin N)) g) = fixCount N g := by
    intro g; unfold fixCount
    rw [← Fintype.card_subtype]; rfl
  have hsum : (∑ g : G N, fixCount N g) =
      ∑ x : Fin N × ZMod 2, fixCount N (Multiplicative.ofAdd x) :=
    (Fintype.sum_equiv Multiplicative.ofAdd _ _ (fun _ => rfl)).symm
  have h2 : ∀ k : Fin N, (∑ c : ZMod 2, fixCount N (Multiplicative.ofAdd (k, c))) =
      fixCount N (Multiplicative.ofAdd (k, 0)) + fixCount N (Multiplicative.ofAdd (k, 1)) := by
    intro k; exact Fin.sum_univ_two _
  have h1 : ∀ k : Fin N, fixCount N (Multiplicative.ofAdd (k, 1)) =
      if k + k = 0 ∧ k ≠ 0 then N‼ else 0 := by
    intro k; split_ifs with h
    · exact fix_c1 N hN k h.1 h.2
    · exact fix_c1_none N hN k h
  rw [← hG, ← hb]
  simp only [hfix]
  rw [hsum, Fintype.sum_prod_type]
  simp only [h2, Finset.sum_add_distrib, fix_c0, h1]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin N), if_pos (Finset.mem_univ _)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_special, smul_eq_mul]
  split_ifs <;> simp

end OMA.P275527

open Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a275527.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  have hb := OMA.P275527.burnside n hn
  rw [← OMA.P275527.a_eq] at hb
  constructor
  · intro ho
    rw [if_neg (Nat.not_even_iff_odd.2 ho), add_zero] at hb
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.factorial_succ] at hb
    rw [Nat.add_sub_cancel]
    symm; apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have : (m + 1) * (OMA.S_oeis_a275527.a (m + 1) * 2) = (m + 1) * m ! := by linarith
    exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
  · intro he
    rw [if_pos he] at hb
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 = (m + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
      show m + 1 + 1 = m + 2 by ring, Nat.doubleFactorial_add_two] at hb
    rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
    symm; apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have : (m + 2) * (OMA.S_oeis_a275527.a (m + 2) * 2) = (m + 2) * (m‼ * (1 + (m + 1)‼)) := by
      rw [mul_add, mul_one]; linarith
    exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
