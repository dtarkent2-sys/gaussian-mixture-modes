module

public import Lemmas.SlabDiskCert

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

lemma psi_mono_near' {m v : ℝ} (hm : 0 ≤ m) (hmv : m ≤ v) (hv : v ≤ 1) :
    (m ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * m ^ 2) ≤
      (v ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
  have h1 : 1 - v ^ 2 ≤ 1 - m ^ 2 := by nlinarith
  have h1p : 0 ≤ 1 - m ^ 2 := by nlinarith
  have h2 : Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * m ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2p : 0 ≤ Real.exp (-(1 / 2 : ℝ) * v ^ 2) := (Real.exp_pos _).le
  have hmain := mul_le_mul h1 h2 h2p h1p
  have e1 : (m ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * m ^ 2)
      = -((1 - m ^ 2) * Real.exp (-(1 / 2 : ℝ) * m ^ 2)) := by ring
  have e2 : (v ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * v ^ 2)
      = -((1 - v ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := by ring
  rw [e1, e2]
  linarith

lemma psi_antitone_far' {w v : ℝ} (hw : 2 ≤ w) (hwv : w ≤ v) :
    (v ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤
      (w ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = w ^ 2 - 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = v ^ 2 - w ^ 2 := ⟨_, rfl⟩
  have hA3 : 3 ≤ A := by rw [hA]; nlinarith
  have hApos : 0 < A := by linarith
  have hs0 : 0 ≤ s := by rw [hs]; nlinarith
  have hexp : Real.exp (-(1 / 2 : ℝ) * v ^ 2)
      = Real.exp (-(1 / 2 : ℝ) * w ^ 2) * Real.exp (-(1 / 2 : ℝ) * s) := by
    rw [← Real.exp_add, hs]
    congr 1
    ring
  have hv1 : v ^ 2 - 1 = A + s := by rw [hA, hs]; ring
  have hcore : (A + s) * Real.exp (-(1 / 2 : ℝ) * s) ≤ A := by
    have h1 : 1 + s / A ≤ Real.exp (s / 3) := by
      have hle : s / A ≤ s / 3 := div_le_div_of_nonneg_left hs0 (by norm_num) hA3
      have h := Real.add_one_le_exp (s / 3)
      linarith
    have h2 : Real.exp (s / 3) * Real.exp (-(1 / 2 : ℝ) * s) ≤ 1 := by
      rw [← Real.exp_add]
      have hz : s / 3 + -(1 / 2 : ℝ) * s ≤ 0 := by nlinarith
      simpa using Real.exp_le_exp.mpr hz
    have h3 : A * (1 + s / A) = A + s := by
      field_simp
    have h4 : (A + s) * Real.exp (-(1 / 2 : ℝ) * s)
        = A * ((1 + s / A) * Real.exp (-(1 / 2 : ℝ) * s)) := by
      rw [← h3]; ring
    rw [h4]
    have hstep : (1 + s / A) * Real.exp (-(1 / 2 : ℝ) * s)
        ≤ Real.exp (s / 3) * Real.exp (-(1 / 2 : ℝ) * s) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hfin : (1 + s / A) * Real.exp (-(1 / 2 : ℝ) * s) ≤ 1 := le_trans hstep h2
    nlinarith
  rw [hv1, hexp]
  have hew : 0 < Real.exp (-(1 / 2 : ℝ) * w ^ 2) := Real.exp_pos _
  have hstep2 : (A + s) * (Real.exp (-(1 / 2 : ℝ) * w ^ 2) * Real.exp (-(1 / 2 : ℝ) * s))
      = ((A + s) * Real.exp (-(1 / 2 : ℝ) * s)) * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by ring
  rw [hstep2]
  have hfin := mul_le_mul_of_nonneg_right hcore hew.le
  rw [hA] at hfin ⊢
  exact hfin

lemma exp_le_one_div_one_sub' {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 / (1 - t) := by
  have ht : 0 < 1 - t := by linarith
  have hb := Real.exp_bound' (x := t) h0 (le_trans h1 (by norm_num)) (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, t ^ m / (m.factorial : ℝ))
      + t ^ 2 * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ).factorial * ((2 : ℕ) : ℝ)) = 1 + t + 3 * t ^ 2 / 4 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [hsum] at hb
  refine le_trans hb ?_
  rw [le_div_iff₀ ht]
  have hprod : (1 + t + 3 * t ^ 2 / 4) * (1 - t) = 1 - (t ^ 2 / 4 + 3 * t ^ 3 / 4) := by ring
  rw [hprod]
  have ht2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
  have ht3 : (0 : ℝ) ≤ t ^ 3 := by positivity
  linarith

lemma abs_mul_sub_le_of_bounds' {g e L U ap ep : ℝ} (hL : L ≤ e) (hU : e ≤ U)
    (h1 : |g * ((L + U) / 2) - ap| ≤ ep / 2) (h2 : |g| * ((U - L) / 2) ≤ ep / 2) :
    |g * e - ap| ≤ ep := by
  have hmid : |g * e - g * ((L + U) / 2)| ≤ |g| * ((U - L) / 2) := by
    have heq : g * e - g * ((L + U) / 2) = g * (e - (L + U) / 2) := by ring
    rw [heq, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg g)
    rw [abs_le]
    constructor <;> linarith
  have he : g * e - ap = (g * e - g * ((L + U) / 2)) + (g * ((L + U) / 2) - ap) := by ring
  rw [he]
  have := abs_add_le_abs_add_abs (g * e - g * ((L + U) / 2)) (g * ((L + U) / 2) - ap)
  linarith

lemma exp_le_exp_neg_of_abs_ge {S : Slab2D} {p : Pt2} {A : ℝ} (hA0 : 0 ≤ A)
    (h : A ≤ |normProj S p|) :
    Real.exp (-(1 / 2 : ℝ) * (normProj S p) ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * A ^ 2) := by
  apply Real.exp_le_exp.mpr
  have h3 : (normProj S p) ^ 2 = |normProj S p| ^ 2 := (sq_abs _).symm
  have h2 : A ^ 2 ≤ (normProj S p) ^ 2 := by rw [h3]; nlinarith
  linarith

lemma exp_le_exp_neg_of_abs_le {S : Slab2D} {p : Pt2} {A : ℝ}
    (h : |normProj S p| ≤ A) :
    Real.exp (-(1 / 2 : ℝ) * A ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * (normProj S p) ^ 2) := by
  apply Real.exp_le_exp.mpr
  have h3 : (normProj S p) ^ 2 = |normProj S p| ^ 2 := (sq_abs _).symm
  have hnn : 0 ≤ |normProj S p| := abs_nonneg _
  have h2 : (normProj S p) ^ 2 ≤ A ^ 2 := by rw [h3]; nlinarith
  linarith

lemma psi_far_of_lo {S : Slab2D} {p x : Pt2} {r A w s Eu hi : ℝ}
    (hr : r = 1 / 200) (hx : distSq x p ≤ r ^ 2) (hA : 0 ≤ A)
    (hpA : A ≤ |normProj S p|) (hw : w = A - r) (hw2 : 2 ≤ w)
    (hEu : Real.exp (-(1 / 2 : ℝ) * A ^ 2) ≤ Eu)
    (hsdef : s = (A ^ 2 - w ^ 2) / 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hhi : (w ^ 2 - 1) * (Eu * (1 / (1 - s))) ≤ hi) :
    (normProj S x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj S x) ^ 2) ≤ hi := by
  have hr0 : 0 < r := by rw [hr]; norm_num
  have h1 : |normProj S x - normProj S p| ≤ r := by
    rw [abs_sub_comm]
    refine le_trans (abs_normProj_sub_le S x p) ?_
    have h2 : Real.sqrt (distSq x p) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hx
    have h3 : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr0.le
    rw [h3] at h2
    exact h2
  have h4 : w ≤ |normProj S x| := by
    have htri : |normProj S p| ≤ |normProj S x - normProj S p| + |normProj S x| := by
      have h := abs_add_le_abs_add_abs (normProj S p - normProj S x) (normProj S x)
      have he : (normProj S p - normProj S x) + normProj S x = normProj S p := by ring
      rw [he] at h
      rw [abs_sub_comm (normProj S p) (normProj S x)] at h
      exact h
    linarith
  have hfar := psi_antitone_far' hw2 h4
  have heq1 : (normProj S x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj S x) ^ 2)
      = ((|normProj S x|) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (|normProj S x|) ^ 2) := by
    rw [sq_abs]
  rw [heq1]
  have hexp2 : Real.exp (-(1 / 2 : ℝ) * w ^ 2) ≤ Eu * (1 / (1 - s)) := by
    have hE : Real.exp (-(1 / 2 : ℝ) * w ^ 2)
        = Real.exp (-(1 / 2 : ℝ) * A ^ 2) * Real.exp s := by
      rw [← Real.exp_add]
      congr 1
      rw [hsdef]
      ring
    rw [hE]
    have hpos : 0 < Eu := lt_of_lt_of_le (Real.exp_pos _) hEu
    exact mul_le_mul hEu (exp_le_one_div_one_sub' hs0 hs1) (Real.exp_pos s).le hpos.le
  have hwpos : 0 < w ^ 2 - 1 := by nlinarith
  have h2' : (w ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * w ^ 2)
      ≤ (w ^ 2 - 1) * (Eu * (1 / (1 - s))) :=
    mul_le_mul_of_nonneg_left hexp2 hwpos.le
  exact le_trans (le_trans hfar h2') hhi

lemma psi_near_of_hi {S : Slab2D} {p x : Pt2} {r A w t El hi : ℝ}
    (hr : r = 1 / 200) (hx : distSq x p ≤ r ^ 2) (hA : 0 ≤ A)
    (hpA : |normProj S p| ≤ A) (hw : w = A + r) (hw1 : w ≤ 1)
    (hEl : El ≤ Real.exp (-(1 / 2 : ℝ) * A ^ 2))
    (htdef : t = (w ^ 2 - A ^ 2) / 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (hhi : (w ^ 2 - 1) * (El * (1 - t)) ≤ hi) :
    (normProj S x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj S x) ^ 2) ≤ hi := by
  have hr0 : 0 < r := by rw [hr]; norm_num
  have h1 : |normProj S x - normProj S p| ≤ r := by
    rw [abs_sub_comm]
    refine le_trans (abs_normProj_sub_le S x p) ?_
    have h2 : Real.sqrt (distSq x p) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hx
    have h3 : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr0.le
    rw [h3] at h2
    exact h2
  have h4 : |normProj S x| ≤ w := by
    have htri : |normProj S x| ≤ |normProj S p| + |normProj S x - normProj S p| := by
      have h := abs_add_le_abs_add_abs (normProj S p) (normProj S x - normProj S p)
      have he : normProj S p + (normProj S x - normProj S p) = normProj S x := by ring
      rw [he] at h
      exact h
    linarith
  have hmono := psi_mono_near' (abs_nonneg _) h4 hw1
  have heq1 : (normProj S x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj S x) ^ 2)
      = ((|normProj S x|) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (|normProj S x|) ^ 2) := by
    rw [sq_abs]
  rw [heq1]
  refine le_trans hmono ?_
  have hexp2 : El * (1 - t) ≤ Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
    have hE : Real.exp (-(1 / 2 : ℝ) * w ^ 2)
        = Real.exp (-(1 / 2 : ℝ) * A ^ 2) * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      rw [htdef]
      ring
    rw [hE]
    have hle : 1 - t ≤ Real.exp (-t) := by
      have h := Real.add_one_le_exp (-t)
      linarith
    have h0t : 0 ≤ 1 - t := by linarith
    calc El * (1 - t) ≤ Real.exp (-(1 / 2 : ℝ) * A ^ 2) * (1 - t) :=
          mul_le_mul_of_nonneg_right hEl h0t
      _ ≤ Real.exp (-(1 / 2 : ℝ) * A ^ 2) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  have hwneg : w ^ 2 - 1 ≤ 0 := by nlinarith
  have h2' : (w ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * w ^ 2) ≤ (w ^ 2 - 1) * (El * (1 - t)) :=
    mul_le_mul_of_nonpos_left hexp2 hwneg
  exact le_trans h2' hhi

noncomputable def pentaS : Fin 5 → Slab2D := fun i =>
  match i.val with
  | 0 => ⟨Real.arctan ((1632 : ℝ) / 2015), 25 / 16⟩
  | 1 => ⟨Real.pi - Real.arctan ((352 : ℝ) / 135), 25 / 16⟩
  | 2 => ⟨Real.pi - Real.arctan ((-76 : ℝ) / 1443), 25 / 16⟩
  | 3 => ⟨Real.pi - Real.arctan ((-1419 : ℝ) / 380), 25 / 16⟩
  | _ => ⟨Real.arctan ((-432 : ℝ) / 665), 25 / 16⟩

noncomputable def pentaA : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (2015 : ℝ) / 2593
  | 1 => -135 / 377
  | 2 => -1443 / 1445
  | 3 => -380 / 1469
  | _ => 665 / 793

noncomputable def pentaB : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (1632 : ℝ) / 2593
  | 1 => 352 / 377
  | 2 => -76 / 1445
  | 3 => -1419 / 1469
  | _ => -432 / 793

lemma penta_cos : ∀ i, Real.cos (pentaS i).angle = pentaA i := by
  intro i
  fin_cases i <;> simp only [pentaS, pentaA]
  · exact cos_arctan_pyth (by norm_num) (by norm_num) (by norm_num)
  · rw [Real.cos_pi_sub]
    rw [cos_arctan_pyth (a := 135) (b := 352) (c := 377) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.cos_pi_sub]
    rw [cos_arctan_pyth (a := 1443) (b := -76) (c := 1445) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.cos_pi_sub]
    rw [cos_arctan_pyth (a := 380) (b := -1419) (c := 1469) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · exact cos_arctan_pyth (a := 665) (b := -432) (c := 793) (by norm_num) (by norm_num) (by norm_num)

lemma penta_sin : ∀ i, Real.sin (pentaS i).angle = pentaB i := by
  intro i
  fin_cases i <;> simp only [pentaS, pentaB]
  · exact sin_arctan_pyth (by norm_num) (by norm_num) (by norm_num)
  · rw [Real.sin_pi_sub]
    rw [sin_arctan_pyth (a := 135) (b := 352) (c := 377) (by norm_num) (by norm_num) (by norm_num)]
  · rw [Real.sin_pi_sub]
    rw [sin_arctan_pyth (a := 1443) (b := -76) (c := 1445) (by norm_num) (by norm_num) (by norm_num)]
  · rw [Real.sin_pi_sub]
    rw [sin_arctan_pyth (a := 380) (b := -1419) (c := 1469) (by norm_num) (by norm_num) (by norm_num)]
  · exact sin_arctan_pyth (a := 665) (b := -432) (c := 793) (by norm_num) (by norm_num) (by norm_num)

noncomputable def pentaP : Fin 15 → Pt2 := fun j =>
  match j.val with
  | 0 => (483287 / 1000000, 27368 / 15625)
  | 1 => (637521 / 1000000, -850783 / 500000)
  | 2 => (-694869 / 500000, -1171031 / 1000000)
  | 3 => (362949 / 200000, 6149 / 62500)
  | 4 => (-75933 / 50000, 998729 / 1000000)
  | 5 => (-1917079 / 1000000, -47251 / 500000)
  | 6 => (-696209 / 1000000, 894467 / 500000)
  | 7 => (1612863 / 1000000, -520617 / 500000)
  | 8 => (1496847 / 1000000, 1202219 / 1000000)
  | 9 => (-497279 / 1000000, -370917 / 200000)
  | 10 => (-25903 / 20000, -24173 / 5000)
  | 11 => (3892243 / 1000000, 126017 / 40000)
  | 12 => (4200579 / 1000000, -3409 / 1250)
  | 13 => (-898177 / 500000, 2338621 / 500000)
  | _ => (-625737 / 125000, -261963 / 1000000)

end GmmModes
