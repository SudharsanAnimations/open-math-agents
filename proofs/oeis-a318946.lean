import OMAStatements.S_oeis_a318946
import Mathlib

/-! Proof for OEIS A318946: a non-decreasing Dyck path is either U A D with A non-decreasing, or a pyramid
U^i D^i followed by a nonempty non-decreasing path B (first-return decomposition; the part under the first
return has no valley because its valleys would lie above the valley at altitude 0). This gives a bijective
recursion for the total number c_k(n) of valleys at altitude k, which after differencing reads
c_k(n+2) = 2c_k(n+1) + c_(k-1)(n+1) - c_(k-1)(n) + [k = 0] N(n+1), with N(n+2) = 3N(n+1) - N(n) for the
number of paths. Eliminating c_0 and N yields the order-4 recurrence for c_1, and the g.f. follows by
coefficient comparison.
Credit: Sudharsan Rajendiran -/

namespace OMA.P318946
open OMA.S_oeis_a318946 Finset

def st (b : Bool) : ℤ := if b then 1 else -1

def ok : ℤ → List Bool → Prop
  | h, [] => h = 0
  | h, b :: l => 0 ≤ h ∧ ok (h + st b) l

lemma height_nil : height [] = 0 := by simp [height]

lemma height_cons (b : Bool) (l : List Bool) : height (b :: l) = st b + height l := by
  simp [height, st]

lemma dyck_gen (l : List Bool) : ∀ h : ℤ,
    ((∀ i ≤ l.length, 0 ≤ h + height (l.take i)) ∧ h + height l = 0) ↔ ok h l := by
  induction l with
  | nil =>
    intro h
    simp only [List.length_nil, List.take_nil, height_nil, add_zero, ok]
    constructor
    · rintro ⟨-, h2⟩; exact h2
    · intro h0; exact ⟨fun _ _ => by omega, h0⟩
  | cons b l ih =>
    intro h
    rw [ok, ← ih (h + st b)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa [height_nil] using h1 0 (by simp), fun i hi => ?_, ?_⟩
      · have := h1 (i + 1) (by simp; omega)
        rw [List.take_succ_cons, height_cons] at this; linarith
      · rw [height_cons] at h2; linarith
    · rintro ⟨h0, h1, h2⟩
      refine ⟨fun i hi => ?_, by rw [height_cons]; linarith⟩
      rcases i with _ | i
      · simpa [height_nil] using h0
      · rw [List.take_succ_cons, height_cons]
        have := h1 i (by simp at hi; omega); linarith

lemma dyck_iff (l : List Bool) : IsDyckPath l ↔ ok 0 l := by
  rw [← dyck_gen]; simp [IsDyckPath]

lemma ok_height {h : ℤ} {l : List Bool} (hl : ok h l) : h + height l = 0 :=
  ((dyck_gen l h).2 hl).2

lemma ok_nonneg {h : ℤ} {l : List Bool} (hl : ok h l) : 0 ≤ h := by
  cases l with
  | nil => simp only [ok] at hl; omega
  | cons b l => exact hl.1

lemma ok_append (Y : List Bool) (h : ℤ) (hh : 0 ≤ h) (hY : ok h Y) :
    ∀ (X : List Bool) (a : ℤ), ok a X → ok (a + h) (X ++ Y) := by
  intro X
  induction X with
  | nil => intro a ha; simp only [ok] at ha; subst ha; simpa using hY
  | cons b X ih =>
    intro a ha
    refine ⟨by linarith [ha.1], ?_⟩
    have := ih (a + st b) ha.2
    rwa [show a + h + st b = a + st b + h by ring]

lemma ok_rep_true (Y : List Bool) : ∀ (m : ℕ) (h : ℤ), 0 ≤ h →
    (ok h (List.replicate m true ++ Y) ↔ ok (h + m) Y) := by
  intro m
  induction m with
  | zero => intro h _; simp
  | succ m ih =>
    intro h hh
    rw [List.replicate_succ, List.cons_append, ok, ih (h + st true) (by simp [st]; linarith)]
    simp only [st, if_true]
    push_cast
    rw [show h + 1 + (m : ℤ) = h + (m + 1) by ring]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨hh, h1⟩⟩

lemma ok_rep_false : ∀ m : ℕ, ok (m : ℤ) (List.replicate m false) := by
  intro m
  induction m with
  | zero => simp [ok]
  | succ m ih =>
    rw [List.replicate_succ, ok]
    refine ⟨by positivity, ?_⟩
    simp only [st]; push_cast
    rwa [show (m : ℤ) + 1 + -1 = m by ring]

lemma ok_pyr (j : ℕ) : ok 0 (List.replicate j true ++ List.replicate j false) := by
  rw [ok_rep_true _ j 0 le_rfl, zero_add]; exact ok_rep_false j

lemma v_true (h : ℤ) (l : List Bool) : valleys h (true :: l) = valleys (h + 1) l := by
  simp [valleys]

lemma v_ft (h : ℤ) (l : List Bool) :
    valleys h (false :: true :: l) = (h - 1) :: valleys (h - 1) (true :: l) := by
  simp [valleys]

lemma v_ff (h : ℤ) (l : List Bool) :
    valleys h (false :: false :: l) = valleys (h - 1) (false :: l) := by
  simp [valleys]

lemma v_f (h : ℤ) : valleys h [false] = [] := by simp [valleys]

lemma v_nil (h : ℤ) : valleys h [] = [] := by simp [valleys]

end OMA.P318946
namespace OMA.P318946
open OMA.S_oeis_a318946 Finset

lemma v_shift (l : List Bool) : ∀ h c : ℤ, valleys (h + c) l = (valleys h l).map (· + c) := by
  induction l with
  | nil => intro h c; simp [v_nil]
  | cons b l ih =>
    intro h c
    cases b with
    | true => rw [v_true, v_true, ← ih (h + 1) c]; ring_nf
    | false =>
      cases l with
      | nil => simp [v_f]
      | cons b' l' =>
        cases b' with
        | true =>
          rw [v_ft, v_ft, List.map_cons, ← ih (h - 1) c]
          rw [show h + c - 1 = h - 1 + c by ring]
        | false =>
          rw [v_ff, v_ff, ← ih (h - 1) c]
          rw [show h + c - 1 = h - 1 + c by ring]

lemma v_append_false (Y : List Bool) (X : List Bool) : ∀ h : ℤ,
    valleys h (X ++ false :: Y) = valleys h X ++ valleys (h + height X) (false :: Y) := by
  induction X with
  | nil => intro h; simp [v_nil, height_nil]
  | cons b X ih =>
    intro h
    cases b with
    | true =>
      rw [List.cons_append, v_true, v_true, ih, height_cons]
      simp only [st, if_true]
      rw [show h + 1 + height X = h + (1 + height X) by ring]
    | false =>
      cases X with
      | nil =>
        simp only [List.nil_append, List.cons_append]
        rw [v_ff, v_f, height_cons, height_nil]
        simp [st]; ring_nf
      | cons b' X' =>
        cases b' with
        | true =>
          rw [List.cons_append, List.cons_append, v_ft, v_ft, ← List.cons_append, ih,
            List.cons_append, height_cons (false)]
          congr 3
          simp [st]; ring
        | false =>
          rw [List.cons_append, List.cons_append, v_ff, v_ff, ← List.cons_append, ih]
          congr 2
          simp [height_cons, st]; ring

lemma v_nonneg (l : List Bool) : ∀ h : ℤ, ok h l → ∀ v ∈ valleys h l, 0 ≤ v := by
  induction l with
  | nil => intro h _ v hv; simp [v_nil] at hv
  | cons b l ih =>
    intro h hl v hv
    cases b with
    | true => rw [v_true] at hv; exact ih (h + 1) (by simpa [st] using hl.2) v hv
    | false =>
      cases l with
      | nil => simp [v_f] at hv
      | cons b' l' =>
        have h2 : ok (h - 1) (b' :: l') := by simpa [st, sub_eq_add_neg] using hl.2
        cases b' with
        | true =>
          rw [v_ft] at hv
          rcases List.mem_cons.1 hv with rfl | hv
          · exact h2.1
          · exact ih (h - 1) h2 v hv
        | false =>
          rw [v_ff] at hv
          exact ih (h - 1) h2 v hv

lemma v_rep_true (Y : List Bool) : ∀ (m : ℕ) (h : ℤ),
    valleys h (List.replicate m true ++ Y) = valleys (h + m) Y := by
  intro m
  induction m with
  | zero => intro h; simp
  | succ m ih =>
    intro h
    rw [List.replicate_succ, List.cons_append, v_true, ih]; push_cast; ring_nf

lemma v_pyr (Y : List Bool) : ∀ (i : ℕ) (h : ℤ),
    valleys h (List.replicate (i + 1) false ++ true :: Y) =
      (h - (i + 1)) :: valleys (h - (i + 1)) (true :: Y) := by
  intro i
  induction i with
  | zero => intro h; simp [v_ft]
  | succ i ih =>
    intro h
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append, v_ff,
      ← List.cons_append, ← List.replicate_succ, ih]
    push_cast
    rw [show h - 1 - ((i : ℤ) + 1) = h - (i + 1 + 1) by ring]

lemma novalley (A : List Bool) : ∀ h : ℕ, ok h A → valleys h A = [] →
    ∃ j : ℕ, A = List.replicate j true ++ List.replicate (j + h) false := by
  induction A with
  | nil =>
    intro h hA _
    simp only [ok] at hA
    have : h = 0 := by exact_mod_cast hA
    subst this; exact ⟨0, rfl⟩
  | cons b A ih =>
    intro h hA hv
    cases b with
    | true =>
      rw [v_true] at hv
      have h2 : ok ((h + 1 : ℕ) : ℤ) A := by simpa [st] using hA.2
      obtain ⟨j, hj⟩ := ih (h + 1) h2 (by simpa using hv)
      refine ⟨j + 1, ?_⟩
      rw [hj, List.replicate_succ, List.cons_append, show j + (h + 1) = j + 1 + h by ring]
    | false =>
      cases A with
      | nil =>
        have := hA.2; simp [ok, st] at this
        have : h = 1 := by omega
        subst this; exact ⟨0, rfl⟩
      | cons b' A' =>
        cases b' with
        | true => rw [v_ft] at hv; simp at hv
        | false =>
          have h2 : ok ((h : ℤ) - 1) (false :: A') := by simpa [st, sub_eq_add_neg] using hA.2
          have h3 := h2.1
          obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
          rw [v_ff] at hv
          push_cast at h2 hv
          simp only [add_sub_cancel_right] at h2 hv
          obtain ⟨j, hj⟩ := ih h' h2 hv
          rcases j with _ | j
          · exact ⟨0, by rw [hj]; simp [List.replicate_succ]⟩
          · simp [List.replicate_succ] at hj

lemma first_return : ∀ (n : ℕ) (l : List Bool) (h : ℤ), l.length ≤ n → 0 ≤ h → ok (h + 1) l →
    ∃ A B, l = A ++ false :: B ∧ ok 0 A ∧ ok h B := by
  intro n
  induction n with
  | zero =>
    intro l h hl hh hok
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simp only [ok] at hok; omega
  | succ n ih =>
    intro l h hl hh hok
    cases l with
    | nil => simp only [ok] at hok; omega
    | cons b l' =>
      cases b with
      | false => exact ⟨[], l', rfl, rfl, by simpa [st] using hok.2⟩
      | true =>
        have h2 : ok (h + 1 + 1) l' := by simpa [st] using hok.2
        obtain ⟨A1, B1, rfl, hA1, hB1⟩ := ih l' (h + 1) (by simp at hl; omega) (by linarith) h2
        obtain ⟨A2, B2, rfl, hA2, hB2⟩ := ih B1 h (by simp at hl; omega) hh hB1
        refine ⟨true :: (A1 ++ false :: A2), B2, by simp, ?_, hB2⟩
        refine ⟨le_rfl, ?_⟩
        have := ok_append (false :: A2) 1 (by norm_num) ⟨by norm_num, by simpa [st] using hA2⟩ A1 0 hA1
        simpa [st] using this

end OMA.P318946
namespace OMA.P318946
open OMA.S_oeis_a318946 Finset

lemma mem_S (n : ℕ) (l : List Bool) : l ∈ nonDecDyckPaths n ↔
    l.length = 2 * n ∧ ok 0 l ∧ (valleys 0 l).Pairwise (· ≤ ·) := by
  unfold nonDecDyckPaths
  rw [Finset.mem_filter, Finset.mem_image, dyck_iff]
  constructor
  · rintro ⟨⟨f, -, rfl⟩, h1, h2⟩; exact ⟨by simp, h1, h2⟩
  · rintro ⟨hl, h1, h2⟩
    refine ⟨⟨fun i => l[i.1]'(by omega), Finset.mem_univ _, ?_⟩, h1, h2⟩
    apply List.ext_getElem <;> simp [hl]

def phi (A : List Bool) : List Bool := true :: (A ++ [false])

def psi (j : ℕ) (B : List Bool) : List Bool :=
  List.replicate (j + 1) true ++ (List.replicate (j + 1) false ++ B)

lemma val_phi (A : List Bool) (hA : ok 0 A) : valleys 0 (phi A) = (valleys 0 A).map (· + 1) := by
  unfold phi
  rw [v_true, v_append_false [] A, v_f, List.append_nil, v_shift A 0 1]

lemma ok_ne_false (l : List Bool) (hl : ok 0 (false :: l)) : False := by
  have := ok_nonneg hl.2; simp [st] at this

lemma val_psi (j : ℕ) (B : List Bool) (hB : ok 0 B) (hne : B ≠ []) :
    valleys 0 (psi j B) = 0 :: valleys 0 B := by
  rcases B with _ | ⟨b, B'⟩
  · exact absurd rfl hne
  · cases b with
    | false => exact (ok_ne_false B' hB).elim
    | true =>
      unfold psi
      rw [v_rep_true, v_pyr]
      have e : (0 : ℤ) + ((j + 1 : ℕ) : ℤ) - ((j : ℤ) + 1) = 0 := by push_cast; ring
      rw [e]

lemma ok_phi (A : List Bool) (hA : ok 0 A) : ok 0 (phi A) := by
  refine ⟨le_rfl, ?_⟩
  have := ok_append [false] 1 (by norm_num) (by simp [ok, st]) A 0 hA
  simpa [st] using this

lemma ok_psi (j : ℕ) (B : List Bool) (hB : ok 0 B) : ok 0 (psi j B) := by
  have := ok_append B 0 le_rfl hB _ 0 (ok_pyr (j + 1))
  unfold psi; simpa using this

lemma S_succ (n : ℕ) : nonDecDyckPaths (n + 1) = (nonDecDyckPaths n).image phi ∪
    (range n).biUnion (fun j => (nonDecDyckPaths (n - j)).image (psi j)) := by
  ext l
  simp only [mem_union, mem_image, mem_biUnion, mem_range]
  constructor
  · intro hl
    rw [mem_S] at hl
    obtain ⟨hlen, hok, hnd⟩ := hl
    rcases l with _ | ⟨b, l'⟩
    · simp at hlen
    cases b with
    | false => exact (ok_ne_false l' hok).elim
    | true =>
      have h1 : ok (0 + 1) l' := by simpa [st] using hok.2
      obtain ⟨A, B, rfl, hA, hB⟩ := first_return _ l' 0 le_rfl le_rfl h1
      have hA0 : height A = 0 := by have := ok_height hA; linarith
      rcases B with _ | ⟨b', B'⟩
      · left
        refine ⟨A, ?_, rfl⟩
        rw [mem_S]
        refine ⟨by simp at hlen; omega, hA, ?_⟩
        have e := val_phi A hA
        unfold phi at e
        rw [e, List.pairwise_map] at hnd
        exact hnd.imp (fun h => by linarith)
      · cases b' with
        | false => exact (ok_ne_false B' hB).elim
        | true =>
          right
          have hv : valleys 0 (true :: (A ++ false :: true :: B')) =
              (valleys 0 A).map (· + 1) ++ 0 :: valleys 0 (true :: B') := by
            rw [v_true, v_append_false, hA0, v_ft, v_shift A 0 1]
            norm_num
          rw [hv, List.pairwise_append] at hnd
          have hvA : valleys 0 A = [] := by
            by_contra hne
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
            have h3 := hnd.2.2 (x + 1) (List.mem_map_of_mem hx) 0 List.mem_cons_self
            have h4 := v_nonneg A 0 hA x hx
            linarith
          obtain ⟨j, hj⟩ := novalley A 0 (by simpa using hA) (by simpa using hvA)
          simp only [add_zero] at hj
          subst hj
          simp only [List.length_cons, List.length_append, List.length_replicate] at hlen
          refine ⟨j, by omega, true :: B', ?_, ?_⟩
          · rw [mem_S]
            exact ⟨by simp; omega, hB, hnd.2.1.of_cons⟩
          · unfold psi
            have e : List.replicate (j + 1) false = List.replicate j false ++ [false] := by
              rw [List.replicate_succ']
            rw [e, List.replicate_succ]
            simp
  · rintro (⟨A, hA, rfl⟩ | ⟨j, hj, B, hB, rfl⟩)
    · rw [mem_S] at hA ⊢
      obtain ⟨hlen, hok, hnd⟩ := hA
      refine ⟨by simp [phi]; omega, ok_phi A hok, ?_⟩
      rw [val_phi A hok, List.pairwise_map]
      exact hnd.imp (fun h => by linarith)
    · rw [mem_S] at hB ⊢
      obtain ⟨hlen, hok, hnd⟩ := hB
      have hne : B ≠ [] := by intro h; subst h; simp at hlen; omega
      refine ⟨by simp [psi]; omega, ok_psi j B hok, ?_⟩
      rw [val_psi j B hok hne]
      exact List.pairwise_cons.2 ⟨fun y hy => v_nonneg B 0 hok y hy, hnd⟩

lemma psi_ne_lt (i j : ℕ) (B B' : List Bool) (hij : i < j) : psi i B ≠ psi j B' := by
  intro h
  unfold psi at h
  obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
  have e : List.replicate (i + 1 + d + 1) true = List.replicate (i + 1) true ++ List.replicate (d + 1) true := by
    rw [← List.replicate_add, show i + 1 + (d + 1) = i + 1 + d + 1 by ring]
  rw [e, List.append_assoc] at h
  have h2 := List.append_cancel_left h
  simp [List.replicate_succ] at h2

lemma sum_S_succ (g : List Bool → ℤ) (n : ℕ) :
    ∑ l ∈ nonDecDyckPaths (n + 1), g l = ∑ A ∈ nonDecDyckPaths n, g (phi A) +
      ∑ j ∈ range n, ∑ B ∈ nonDecDyckPaths (n - j), g (psi j B) := by
  rw [S_succ, sum_union, sum_image, sum_biUnion]
  · congr 1
    apply sum_congr rfl
    intro j _
    rw [sum_image]
    intro x _ y _ h
    simpa [psi] using h
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro l hl1 hl2
    simp only [mem_image] at hl1 hl2
    obtain ⟨B, -, rfl⟩ := hl1
    obtain ⟨B', -, heq⟩ := hl2
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact psi_ne_lt i j B B' h heq.symm
    · exact psi_ne_lt j i B' B h heq
  · intro x _ y _ h
    simpa [phi] using h
  · rw [disjoint_left]
    intro l hl1 hl2
    simp only [mem_image, mem_biUnion, mem_range] at hl1 hl2
    obtain ⟨A, hA, rfl⟩ := hl1
    obtain ⟨j, hj, B, hB, heq⟩ := hl2
    rw [mem_S] at hA hB
    have hne : B ≠ [] := by intro h; subst h; simp at hB; omega
    have e1 := val_phi A hA.2.1
    have e2 := val_psi j B hB.2.1 hne
    rw [heq, e1] at e2
    have h0 : (0 : ℤ) ∈ (valleys 0 A).map (· + 1) := by rw [e2]; exact List.mem_cons_self
    obtain ⟨x, hx, hx0⟩ := List.mem_map.1 h0
    have := v_nonneg A 0 hA.2.1 x hx
    linarith

def NN (n : ℕ) : ℤ := ((nonDecDyckPaths n).card : ℤ)

def cc (k : ℤ) (n : ℕ) : ℤ := (T n k : ℤ)

lemma cc_eq (k : ℤ) (n : ℕ) : cc k n = ∑ l ∈ nonDecDyckPaths n, (((valleys 0 l).count k : ℕ) : ℤ) := by
  unfold cc T; push_cast; rfl

lemma NN_eq (n : ℕ) : NN n = ∑ l ∈ nonDecDyckPaths n, (1 : ℤ) := by
  unfold NN; simp

lemma rec_c (k : ℤ) (n : ℕ) : cc k (n + 1) =
    cc (k - 1) n + ∑ j ∈ range n, (cc k (n - j) + if k = 0 then NN (n - j) else 0) := by
  rw [cc_eq, sum_S_succ, cc_eq]
  congr 1
  · apply sum_congr rfl
    intro A hA
    rw [mem_S] at hA
    rw [val_phi A hA.2.1]
    have := List.count_map_of_injective (valleys 0 A) (· + (1 : ℤ)) (add_left_injective 1) (k - 1)
    simp only [sub_add_cancel] at this
    rw [this]
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [cc_eq, NN_eq]
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl, ← sum_add_distrib]
      apply sum_congr rfl
      intro B hB
      rw [mem_S] at hB
      have hne : B ≠ [] := by intro h; subst h; simp at hB; omega
      rw [val_psi j B hB.2.1 hne, List.count_cons]
      simp
    · rw [if_neg hk, add_zero]
      apply sum_congr rfl
      intro B hB
      rw [mem_S] at hB
      have hne : B ≠ [] := by intro h; subst h; simp at hB; omega
      rw [val_psi j B hB.2.1 hne, List.count_cons]
      simp [Ne.symm hk]

lemma rec_N (n : ℕ) : NN (n + 1) = NN n + ∑ j ∈ range n, NN (n - j) := by
  rw [NN_eq, sum_S_succ, NN_eq]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [NN_eq]

lemma cc_neg (k : ℤ) (hk : k < 0) (n : ℕ) : cc k n = 0 := by
  rw [cc_eq]
  apply sum_eq_zero
  intro l hl
  rw [mem_S] at hl
  have : (valleys 0 l).count k = 0 := by
    apply List.count_eq_zero.2
    intro hm
    have := v_nonneg l 0 hl.2.1 k hm
    omega
  rw [this]; rfl

lemma S_zero : nonDecDyckPaths 0 = {[]} := by
  ext l
  rw [mem_S, mem_singleton]
  constructor
  · rintro ⟨h, -, -⟩; exact List.length_eq_zero_iff.1 h
  · rintro rfl; exact ⟨rfl, rfl, by simp [v_nil]⟩

lemma NN_zero : NN 0 = 1 := by simp [NN, S_zero]

lemma cc_zero (k : ℤ) : cc k 0 = 0 := by
  rw [cc_eq, S_zero]; simp [v_nil]

lemma NN_one : NN 1 = 1 := by rw [rec_N]; simp [NN_zero]

lemma cc_one (k : ℤ) : cc k 1 = 0 := by rw [rec_c]; simp [cc_zero]

lemma rec2_c (k : ℤ) (n : ℕ) : cc k (n + 2) =
    2 * cc k (n + 1) + cc (k - 1) (n + 1) - cc (k - 1) n + (if k = 0 then NN (n + 1) else 0) := by
  have h := rec_c k n
  rw [show n + 2 = (n + 1) + 1 by ring, rec_c k (n + 1), sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero]
  linear_combination (-1 : ℤ) * h

lemma RN (n : ℕ) : NN (n + 2) = 3 * NN (n + 1) - NN n := by
  have h := rec_N n
  rw [show n + 2 = (n + 1) + 1 by ring, rec_N (n + 1), sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero]
  linear_combination (-1 : ℤ) * h

lemma R0 (n : ℕ) : cc 0 (n + 2) = 2 * cc 0 (n + 1) + NN (n + 1) := by
  rw [rec2_c, cc_neg (0 - 1) (by norm_num) (n + 1), cc_neg (0 - 1) (by norm_num) n]; simp

lemma R1 (n : ℕ) : cc 1 (n + 2) = 2 * cc 1 (n + 1) + cc 0 (n + 1) - cc 0 n := by
  rw [rec2_c]; norm_num

lemma R2 (n : ℕ) : cc 2 (n + 2) = 2 * cc 2 (n + 1) + cc 1 (n + 1) - cc 1 n := by
  rw [rec2_c]; norm_num

end OMA.P318946
namespace OMA.P318946
open OMA.S_oeis_a318946 Finset

lemma a_eq (n : ℕ) : (a n : ℤ) = cc 1 n := rfl

lemma vals : cc 1 0 = 0 ∧ cc 1 1 = 0 ∧ cc 1 2 = 0 ∧ cc 1 3 = 1 ∧ cc 1 4 = 5 ∧ cc 1 5 = 19 := by
  have n0 := NN_zero; have n1 := NN_one
  have n2 := RN 0; have n3 := RN 1; have n4 := RN 2
  have z0 := cc_zero 0; have z1 := cc_one 0
  have z2 := R0 0; have z3 := R0 1; have z4 := R0 2
  have o0 := cc_zero 1; have o1 := cc_one 1
  have o2 := R1 0; have o3 := R1 1; have o4 := R1 2; have o5 := R1 3
  simp only [zero_add] at *
  norm_num at *
  refine ⟨o0, o1, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma rec_a (m : ℕ) : (a (m + 6) : ℤ) =
    7 * a (m + 5) - 17 * a (m + 4) + 16 * a (m + 3) - 4 * a (m + 2) := by
  simp only [a_eq]
  have r11 : cc 1 (m + 3) = 2 * cc 1 (m + 2) + cc 0 (m + 2) - cc 0 (m + 1) := R1 (m + 1)
  have r12 : cc 1 (m + 4) = 2 * cc 1 (m + 3) + cc 0 (m + 3) - cc 0 (m + 2) := R1 (m + 2)
  have r13 : cc 1 (m + 5) = 2 * cc 1 (m + 4) + cc 0 (m + 4) - cc 0 (m + 3) := R1 (m + 3)
  have r14 : cc 1 (m + 6) = 2 * cc 1 (m + 5) + cc 0 (m + 5) - cc 0 (m + 4) := R1 (m + 4)
  have r00 : cc 0 (m + 2) = 2 * cc 0 (m + 1) + NN (m + 1) := R0 m
  have r01 : cc 0 (m + 3) = 2 * cc 0 (m + 2) + NN (m + 2) := R0 (m + 1)
  have r02 : cc 0 (m + 4) = 2 * cc 0 (m + 3) + NN (m + 3) := R0 (m + 2)
  have r03 : cc 0 (m + 5) = 2 * cc 0 (m + 4) + NN (m + 4) := R0 (m + 3)
  have rN1 : NN (m + 3) = 3 * NN (m + 2) - NN (m + 1) := RN (m + 1)
  have rN2 : NN (m + 4) = 3 * NN (m + 3) - NN (m + 2) := RN (m + 2)
  linear_combination (-2 : ℤ) * r11 + 7 * r12 - 5 * r13 + r14 - r00 + 4 * r01 - 4 * r02 + r03 - rN1 + rN2

end OMA.P318946

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a318946.main := by
  refine ⟨?_, ?_⟩
  · ext m
    have hX : ((1 - 2 * X) ^ 2 * (1 - 3 * X + X ^ 2) : PowerSeries ℤ) = C (1 : ℤ) * X ^ 0 +
        C (-7 : ℤ) * X ^ 1 + C (17 : ℤ) * X ^ 2 + C (-16 : ℤ) * X ^ 3 + C (4 : ℤ) * X ^ 4 := by
      simp only [map_neg, map_one, map_ofNat]; ring
    have hN : (X ^ 3 * (1 - X) ^ 2 : PowerSeries ℤ) =
        X ^ 3 * C (1 : ℤ) + X ^ 4 * C (-2 : ℤ) + X ^ 5 * C (1 : ℤ) := by
      simp only [map_neg, map_one, map_ofNat]; ring
    rw [hX, hN]
    simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow',
      coeff_X_pow, coeff_mul_C]
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := OMA.P318946.vals
    simp only [OMA.P318946.a_eq]
    rcases Nat.lt_or_ge m 6 with hm | hm
    · interval_cases m <;> simp [v0, v1, v2, v3, v4, v5]
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + 6 := ⟨m - 6, by omega⟩
      have h := OMA.P318946.rec_a q
      simp only [OMA.P318946.a_eq] at h
      simp only [if_pos (show 0 ≤ q + 6 by omega), if_pos (show 1 ≤ q + 6 by omega),
        if_pos (show 2 ≤ q + 6 by omega), if_pos (show 3 ≤ q + 6 by omega),
        if_pos (show 4 ≤ q + 6 by omega), if_neg (show ¬ q + 6 = 3 by omega),
        if_neg (show ¬ q + 6 = 4 by omega), if_neg (show ¬ q + 6 = 5 by omega)]
      rw [show q + 6 - 0 = q + 6 by omega, show q + 6 - 1 = q + 5 by omega,
        show q + 6 - 2 = q + 4 by omega, show q + 6 - 3 = q + 3 by omega,
        show q + 6 - 4 = q + 2 by omega]
      linear_combination h
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
      show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
    exact OMA.P318946.rec_a m
