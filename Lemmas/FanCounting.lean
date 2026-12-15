module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmModes

def fam01Idx (m : ℕ) : Finset ℤ :=
  if m % 2 = 0 then
    Finset.Ico (-(m / 2 : ℤ)) (m / 2 : ℤ)
  else
    Finset.Ico (-((m - 1 : ℤ) / 2)) (((m - 1 : ℤ) / 2) + 1)

def fam2Idx (m : ℕ) : Finset ℤ :=
  if m % 2 = 0 then
    Finset.Ico (-(m / 2 : ℤ) + 1) ((m / 2 : ℤ) + 1)
  else
    Finset.Ico (-((m - 1 : ℤ) / 2)) (((m - 1 : ℤ) / 2) + 1)

def upTri (m : ℕ) : Finset (ℤ × ℤ) :=
  (fam01Idx m ×ˢ fam01Idx m).filter (fun p => -(p.1 + p.2) ∈ fam2Idx m)

def dnTri (m : ℕ) : Finset (ℤ × ℤ) :=
  (fam01Idx m ×ˢ fam01Idx m).filter (fun p => -(p.1 + p.2) - 1 ∈ fam2Idx m)

lemma fam01Idx_card (m : ℕ) (hm : 0 < m) : (fam01Idx m).card = m := by
  unfold fam01Idx
  split_ifs with h
  · rw [Int.card_Ico]; omega
  · rw [Int.card_Ico]; omega

lemma fam2Idx_card (m : ℕ) (hm : 0 < m) : (fam2Idx m).card = m := by
  unfold fam2Idx
  split_ifs with h
  · rw [Int.card_Ico]; omega
  · rw [Int.card_Ico]; omega

private lemma card_filter_Ico_sum (a b L R : ℤ) :
    ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p : ℤ × ℤ => L ≤ p.1 + p.2 ∧ p.1 + p.2 < R)).card =
      ∑ j0 ∈ Finset.Ico a b, (min b (R - j0) - max a (L - j0)).toNat := by
  have hsplit : (Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p : ℤ × ℤ => L ≤ p.1 + p.2 ∧ p.1 + p.2 < R) =
      (Finset.Ico a b).biUnion (fun j0 =>
        (Finset.Ico (max a (L - j0)) (min b (R - j0))).map
          ⟨fun j1 => (j0, j1), fun _ _ h => (Prod.ext_iff.mp h).2⟩) := by
    ext ⟨j0, j1⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_biUnion,
      Finset.mem_map]
    constructor
    · rintro ⟨⟨⟨ha0, hb0⟩, ⟨ha1, hb1⟩⟩, hL, hR⟩
      refine ⟨j0, ⟨ha0, hb0⟩, j1, ⟨max_le ha1 (by omega), lt_min hb1 (by omega)⟩, rfl⟩
    · rintro ⟨x, hx, j1', ⟨h1, h2⟩, hpair⟩
      have hx1 : x = j0 := (Prod.ext_iff.mp hpair).1
      have hj1 : j1' = j1 := (Prod.ext_iff.mp hpair).2
      subst hx1 hj1
      have hmax1 : a ≤ j1' := le_trans (le_max_left a (L - x)) h1
      have hmax2 : L - x ≤ j1' := le_trans (le_max_right a (L - x)) h1
      have hmin1 : j1' < b := lt_of_lt_of_le h2 (min_le_left b (R - x))
      have hmin2 : j1' < R - x := lt_of_lt_of_le h2 (min_le_right b (R - x))
      refine ⟨⟨hx, ⟨hmax1, hmin1⟩⟩, by omega, by omega⟩
  rw [hsplit, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j0 _ => ?_
    rw [Finset.card_map, Int.card_Ico]
  · intro x _ y _ hxy
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, hw⟩
    exact hxy (Prod.ext_iff.mp hw).1.symm

private lemma sum_Ico_eq_sum_range (q : ℕ) (f : ℤ → ℕ) :
    ∑ j ∈ Finset.Ico (-(q : ℤ)) (q : ℤ), f j =
      (∑ i ∈ Finset.range q, f (-((i : ℤ) + 1))) + (∑ i ∈ Finset.range q, f (i : ℤ)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico (-((q + 1 : ℕ) : ℤ)) ((q + 1 : ℕ) : ℤ) =
        insert (-((q : ℤ) + 1)) (insert (q : ℤ) (Finset.Ico (-(q : ℤ)) (q : ℤ))) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · rw [ih, Finset.sum_range_succ, Finset.sum_range_succ]
      omega
    · simp only [Finset.mem_Ico]; omega
    · simp only [Finset.mem_insert, Finset.mem_Ico]; omega

private lemma sum_Ico_closed_eq_sum_range (q : ℕ) (f : ℤ → ℕ) :
    ∑ j ∈ Finset.Ico (-(q : ℤ)) ((q : ℤ) + 1), f j =
      f 0 + (∑ i ∈ Finset.range q, f (-((i : ℤ) + 1))) + (∑ i ∈ Finset.range q, f ((i : ℤ) + 1)) := by
  induction q with
  | zero =>
    have hs : Finset.Ico (0 : ℤ) 1 = {0} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    simp [hs]
  | succ q ih =>
    have hsplit : Finset.Ico (-((q + 1 : ℕ) : ℤ)) (((q + 1 : ℕ) : ℤ) + 1) =
        insert (-((q : ℤ) + 1)) (insert ((q : ℤ) + 1) (Finset.Ico (-(q : ℤ)) ((q : ℤ) + 1))) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · rw [ih, Finset.sum_range_succ, Finset.sum_range_succ]
      omega
    · simp only [Finset.mem_Ico]; omega
    · simp only [Finset.mem_insert, Finset.mem_Ico]; omega

private lemma fam01Idx_even (q : ℕ) :
    fam01Idx (2 * q) = Finset.Ico (-(q : ℤ)) (q : ℤ) := by
  have hev : (2 * q) % 2 = 0 := by omega
  unfold fam01Idx
  simp only [hev, ↓reduceIte]
  have hdiv : ((2 * q : ℕ) : ℤ) / 2 = (q : ℤ) := by omega
  rw [hdiv]

private lemma fam2Idx_even (q : ℕ) :
    fam2Idx (2 * q) = Finset.Ico (-(q : ℤ) + 1) ((q : ℤ) + 1) := by
  have hev : (2 * q) % 2 = 0 := by omega
  unfold fam2Idx
  simp only [hev, ↓reduceIte]
  have hdiv : ((2 * q : ℕ) : ℤ) / 2 = (q : ℤ) := by omega
  rw [hdiv]

private lemma fam01Idx_odd (q : ℕ) :
    fam01Idx (2 * q + 1) = Finset.Ico (-(q : ℤ)) ((q : ℤ) + 1) := by
  have hod : ¬ ((2 * q + 1) % 2 = 0) := by omega
  unfold fam01Idx
  simp only [hod, ↓reduceIte]
  have hdiv : (((2 * q + 1 : ℕ) : ℤ) - 1) / 2 = (q : ℤ) := by omega
  rw [hdiv]

private lemma fam2Idx_odd (q : ℕ) :
    fam2Idx (2 * q + 1) = Finset.Ico (-(q : ℤ)) ((q : ℤ) + 1) := by
  have hod : ¬ ((2 * q + 1) % 2 = 0) := by omega
  unfold fam2Idx
  simp only [hod, ↓reduceIte]
  have hdiv : (((2 * q + 1 : ℕ) : ℤ) - 1) / 2 = (q : ℤ) := by omega
  rw [hdiv]

private lemma upTri_even_card (q : ℕ) : (upTri (2 * q)).card = 3 * q ^ 2 := by
  have hfilt : upTri (2 * q) =
      (Finset.Ico (-(q : ℤ)) (q : ℤ) ×ˢ Finset.Ico (-(q : ℤ)) (q : ℤ)).filter
        (fun p : ℤ × ℤ => -(q : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 < (q : ℤ)) := by
    unfold upTri
    rw [fam01Idx_even, fam2Idx_even]
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    omega
  rw [hfilt, card_filter_Ico_sum, sum_Ico_eq_sum_range]
  have hs1 : ∑ i ∈ Finset.range q, (min (q : ℤ) ((q : ℤ) - -((i : ℤ) + 1)) -
      max (-(q : ℤ)) (-(q : ℤ) - -((i : ℤ) + 1))).toNat = ∑ i ∈ Finset.range q, (2 * q - (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  have hs2 : ∑ i ∈ Finset.range q, (min (q : ℤ) ((q : ℤ) - (i : ℤ)) -
      max (-(q : ℤ)) (-(q : ℤ) - (i : ℤ))).toNat = ∑ i ∈ Finset.range q, (2 * q - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  rw [hs1, hs2]
  clear hfilt hs1 hs2
  induction q with
  | zero => simp
  | succ q ih =>
    have s1 : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) - (i + 1)) =
        (∑ i ∈ Finset.range q, (2 * q - (i + 1))) + 2 * q + (q + 1) := by
      have ha : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) - (i + 1)) =
          (∑ i ∈ Finset.range q, (2 * (q + 1) - (i + 1))) + (q + 1) := by
        rw [Finset.sum_range_succ]; omega
      have hb : ∑ i ∈ Finset.range q, (2 * (q + 1) - (i + 1)) =
          ∑ i ∈ Finset.range q, ((2 * q - (i + 1)) + 2) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        omega
      rw [ha, hb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    have s2 : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) - i) =
        (∑ i ∈ Finset.range q, (2 * q - i)) + 2 * q + (q + 2) := by
      have ha : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) - i) =
          (∑ i ∈ Finset.range q, (2 * (q + 1) - i)) + (q + 2) := by
        rw [Finset.sum_range_succ]; omega
      have hb : ∑ i ∈ Finset.range q, (2 * (q + 1) - i) =
          ∑ i ∈ Finset.range q, ((2 * q - i) + 2) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        omega
      rw [ha, hb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    rw [s1, s2]
    nlinarith [ih]

private lemma dnTri_even_card (q : ℕ) : (dnTri (2 * q)).card = (upTri (2 * q)).card := by
  refine Finset.card_bij (fun p _ => (-1 - p.1, -1 - p.2)) ?_ ?_ ?_
  · intro p hp
    unfold dnTri at hp
    unfold upTri
    rw [fam01Idx_even, fam2Idx_even] at hp ⊢
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢
    omega
  · intro p1 _ p2 _ h
    rcases Prod.ext_iff.mp h with ⟨hx, hy⟩
    ext <;> omega
  · intro b hb
    unfold upTri at hb
    unfold dnTri
    rw [fam01Idx_even, fam2Idx_even] at hb ⊢
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hb ⊢
    refine ⟨(-1 - b.1, -1 - b.2), by omega, by ext <;> omega⟩

private lemma upTri_odd_card (q : ℕ) : (upTri (2 * q + 1)).card = 3 * q ^ 2 + 3 * q + 1 := by
  have hfilt : upTri (2 * q + 1) =
      (Finset.Ico (-(q : ℤ)) ((q : ℤ) + 1) ×ˢ Finset.Ico (-(q : ℤ)) ((q : ℤ) + 1)).filter
        (fun p : ℤ × ℤ => -(q : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 < (q : ℤ) + 1) := by
    unfold upTri
    rw [fam01Idx_odd, fam2Idx_odd]
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    omega
  rw [hfilt, card_filter_Ico_sum, sum_Ico_closed_eq_sum_range]
  have h0 : (min ((q : ℤ) + 1) ((q : ℤ) + 1 - 0) - max (-(q : ℤ)) (-(q : ℤ) - 0)).toNat = 2 * q + 1 := by
    omega
  have hs1 : ∑ i ∈ Finset.range q, (min ((q : ℤ) + 1) ((q : ℤ) + 1 - -((i : ℤ) + 1)) -
      max (-(q : ℤ)) (-(q : ℤ) - -((i : ℤ) + 1))).toNat = ∑ i ∈ Finset.range q, (2 * q - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi; omega
  have hs2 : ∑ i ∈ Finset.range q, (min ((q : ℤ) + 1) ((q : ℤ) + 1 - ((i : ℤ) + 1)) -
      max (-(q : ℤ)) (-(q : ℤ) - ((i : ℤ) + 1))).toNat = ∑ i ∈ Finset.range q, (2 * q - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi; omega
  rw [h0, hs1, hs2]
  clear hfilt h0 hs1 hs2
  induction q with
  | zero => simp
  | succ q ih =>
    have hb : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) - i) =
        (∑ i ∈ Finset.range q, (2 * q - i)) + 2 * q + (q + 2) := by
      have ha : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) - i) =
          (∑ i ∈ Finset.range q, (2 * (q + 1) - i)) + (q + 2) := by
        rw [Finset.sum_range_succ]; omega
      have hc : ∑ i ∈ Finset.range q, (2 * (q + 1) - i) =
          ∑ i ∈ Finset.range q, ((2 * q - i) + 2) := by
        refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi; omega
      rw [ha, hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    rw [hb]
    nlinarith [ih]

private lemma dnTri_odd_card (q : ℕ) : (dnTri (2 * q + 1)).card = 3 * q ^ 2 + 3 * q := by
  have hfilt : dnTri (2 * q + 1) =
      (Finset.Ico (-(q : ℤ)) ((q : ℤ) + 1) ×ˢ Finset.Ico (-(q : ℤ)) ((q : ℤ) + 1)).filter
        (fun p : ℤ × ℤ => -(q : ℤ) - 1 ≤ p.1 + p.2 ∧ p.1 + p.2 < (q : ℤ)) := by
    unfold dnTri
    rw [fam01Idx_odd, fam2Idx_odd]
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    omega
  rw [hfilt, card_filter_Ico_sum, sum_Ico_closed_eq_sum_range]
  have h0 : (min ((q : ℤ) + 1) ((q : ℤ) - 0) - max (-(q : ℤ)) (-(q : ℤ) - 1 - 0)).toNat = 2 * q := by
    omega
  have hs1 : ∑ i ∈ Finset.range q, (min ((q : ℤ) + 1) ((q : ℤ) - -((i : ℤ) + 1)) -
      max (-(q : ℤ)) (-(q : ℤ) - 1 - -((i : ℤ) + 1))).toNat = ∑ i ∈ Finset.range q, (2 * q + 1 - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi; omega
  have hs2 : ∑ i ∈ Finset.range q, (min ((q : ℤ) + 1) ((q : ℤ) - ((i : ℤ) + 1)) -
      max (-(q : ℤ)) (-(q : ℤ) - 1 - ((i : ℤ) + 1))).toNat = ∑ i ∈ Finset.range q, (2 * q - 1 - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi; omega
  rw [h0, hs1, hs2]
  clear hfilt h0 hs1 hs2
  induction q with
  | zero => simp
  | succ q ih =>
    have ha : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) + 1 - i) =
        (∑ i ∈ Finset.range q, (2 * q + 1 - i)) + 2 * q + (q + 3) := by
      have hsub1 : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) + 1 - i) =
          (∑ i ∈ Finset.range q, (2 * (q + 1) + 1 - i)) + (q + 3) := by
        rw [Finset.sum_range_succ]; omega
      have hsub2 : ∑ i ∈ Finset.range q, (2 * (q + 1) + 1 - i) =
          ∑ i ∈ Finset.range q, ((2 * q + 1 - i) + 2) := by
        refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi; omega
      rw [hsub1, hsub2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    have hb : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) - 1 - i) =
        (∑ i ∈ Finset.range q, (2 * q - 1 - i)) + 2 * q + (q + 1) := by
      have hsub1 : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) - 1 - i) =
          (∑ i ∈ Finset.range q, (2 * (q + 1) - 1 - i)) + (q + 1) := by
        rw [Finset.sum_range_succ]; omega
      have hsub2 : ∑ i ∈ Finset.range q, (2 * (q + 1) - 1 - i) =
          ∑ i ∈ Finset.range q, ((2 * q - 1 - i) + 2) := by
        refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi; omega
      rw [hsub1, hsub2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    rw [ha, hb]
    nlinarith [ih]

theorem double_triangle_count_eq (m : ℕ) :
    (upTri m).card + (dnTri m).card = (3 * m ^ 2) / 2 := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [upTri_even_card, dnTri_even_card, upTri_even_card]
    have hmul : 3 * (2 * q) ^ 2 = 2 * (6 * q ^ 2) := by ring
    omega
  · rw [upTri_odd_card, dnTri_odd_card]
    have hmul : 3 * (2 * q + 1) ^ 2 = 2 * (6 * q ^ 2 + 6 * q + 1) + 1 := by ring
    omega

end GmmModes

namespace GmmModes

def fanCount (m : ℕ) : ℕ :=
  3 * m ^ 2 + 3 * Nat.choose m 2 + ((upTri m).card + (dnTri m).card)

theorem fan_count_lifted (m : ℕ) :
    fanCount m + 3 * m = Nat.choose (3 * m + 1) 2 + (3 * m ^ 2) / 2 := by
  unfold fanCount
  rw [double_triangle_count_eq, Nat.choose_two_right, Nat.choose_two_right]
  cases m with
  | zero => norm_num
  | succ n =>
    rw [Nat.succ_sub_one, Nat.add_sub_cancel]
    have h : (3 * (n + 1) + 1) * (3 * (n + 1)) =
        2 * (3 * (n + 1)^2 + 3 * (n + 1)) + 3 * ((n + 1)*n) := by ring
    have evenprod : ∃ k, (n + 1)*n = 2*k := by
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact ⟨(2*k+1)*k, by ring⟩
      · exact ⟨(k+1)*(2*k+1), by ring⟩
    obtain ⟨k,hk⟩ := evenprod
    rw [h, hk]
    omega

end GmmModes
