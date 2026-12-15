module

public import Lemmas.PentaExp

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

lemma penta_offset (i : Fin 5) : (pentaS i).offset = 25 / 16 := by
  fin_cases i <;> rfl

lemma normProj_penta (i : Fin 5) (q : Pt2) :
    normProj (pentaS i) q = pentaA i * q.1 + pentaB i * q.2 - 25 / 16 := by
  simp only [normProj, penta_offset i]
  rw [penta_cos i, penta_sin i]

noncomputable def d0Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 9964331 / 10000000
  | 1 => 9949967 / 10000000
  | 2 => 1018861 / 10000000
  | 3 => 33116 / 10000000
  | _ => 1076335 / 10000000

noncomputable def d0El : Fin 5 → ℝ := fun i => d0Eu i - 1 / 10000000

noncomputable def d0Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1 / 10000000
  | 1 => 1 / 10000000
  | 2 => 3 / 10000000
  | 3 => 4 / 10000000
  | _ => 3 / 10000000

noncomputable def d0Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 0).1 + pentaB i * (pentaP 0).2 - 25 / 16) * ((d0El i + d0Eu i) / 2)

noncomputable def d0Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => ((845378 / 10000000 + 1 / 200) ^ 2 - 1) * (d0El 0 * (1 - (845378 / 10000000 * (1 / 200) + 1 / 80000)))
  | 1 => ((1001590 / 10000000 + 1 / 200) ^ 2 - 1) * (d0El 1 * (1 - (1001590 / 10000000 * (1 / 200) + 1 / 80000)))
  | 2 => ((21372412 / 10000000 - 1 / 200) ^ 2 - 1) * (d0Eu 2 * (1 / (1 - (21372412 / 10000000 * (1 / 200) - 1 / 80000))))
  | 3 => ((33794512 / 10000000 - 1 / 200) ^ 2 - 1) * (d0Eu 3 * (1 / (1 - (33794512 / 10000000 * (1 / 200) - 1 / 80000))))
  | _ => ((21114087 / 10000000 - 1 / 200) ^ 2 - 1) * (d0Eu 4 * (1 / (1 - (21114087 / 10000000 * (1 / 200) - 1 / 80000))))

theorem d0_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 0) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d0Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_near_of_hi (S := pentaS 0) (p := pentaP 0) (r := 1 / 200) (A := 845378 / 10000000)
      (w := 845378 / 10000000 + 1 / 200) (t := 845378 / 10000000 * (1 / 200) + 1 / 80000)
      (El := 9964331 / 10000000 - 1 / 10000000) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := 845378 / 10000000) (k := 0) (s := (845378 / 10000000 : ℝ) ^ 2 / 2)
        (T := 9964331 / 10000000 - 1 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d0Hi, d0Eu, d0El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 1) (p := pentaP 0) (r := 1 / 200) (A := 1001590 / 10000000)
      (w := 1001590 / 10000000 + 1 / 200) (t := 1001590 / 10000000 * (1 / 200) + 1 / 80000)
      (El := 9949967 / 10000000 - 1 / 10000000) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := 1001590 / 10000000) (k := 0) (s := (1001590 / 10000000 : ℝ) ^ 2 / 2)
        (T := 9949967 / 10000000 - 1 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d0Hi, d0Eu, d0El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 2) (p := pentaP 0) (r := 1 / 200) (A := 21372412 / 10000000)
      (w := 21372412 / 10000000 - 1 / 200) (s := 21372412 / 10000000 * (1 / 200) - 1 / 80000)
      (Eu := 1018861 / 10000000) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := 21372412 / 10000000) (k := 2) (s := (21372412 / 10000000 : ℝ) ^ 2 / 2 - 2)
        (T := 1018861 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d0Hi, d0Eu, d0El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 3) (p := pentaP 0) (r := 1 / 200) (A := 33794512 / 10000000)
      (w := 33794512 / 10000000 - 1 / 200) (s := 33794512 / 10000000 * (1 / 200) - 1 / 80000)
      (Eu := 33116 / 10000000) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := 33794512 / 10000000) (k := 5) (s := (33794512 / 10000000 : ℝ) ^ 2 / 2 - 5)
        (T := 33116 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d0Hi, d0Eu, d0El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 4) (p := pentaP 0) (r := 1 / 200) (A := 21114087 / 10000000)
      (w := 21114087 / 10000000 - 1 / 200) (s := 21114087 / 10000000 * (1 / 200) - 1 / 80000)
      (Eu := 1076335 / 10000000) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := 21114087 / 10000000) (k := 2) (s := (21114087 / 10000000 : ℝ) ^ 2 / 2 - 2)
        (T := 1076335 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d0Hi, d0Eu, d0El]
      norm_num

theorem d0_hap : ∀ i, |normProj (pentaS i) (pentaP 0) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 0)) ^ 2) - d0Ap i| ≤ d0Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 0))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 0)) ^ 2))
      (L := d0El 0) (U := d0Eu 0) (ap := d0Ap 0) (ep := d0Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := 845378 / 10000000) (k := 0) (s := (845378 / 10000000 : ℝ) ^ 2 / 2)
        (T := 9964331 / 10000000 - 1 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 0) (A := 845378 / 10000000) ?_
      rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 0) (A := 845377 / 10000000) (by norm_num) ?_) ?_
      · rw [normProj_penta]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := 845377 / 10000000) (k := 0) (s := (845377 / 10000000 : ℝ) ^ 2 / 2)
          (T := 9964331 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta]
      simp only [d0Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d0Ep]
      norm_num
    · rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP, d0El, d0Eu, d0Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 0))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 0)) ^ 2))
      (L := d0El 1) (U := d0Eu 1) (ap := d0Ap 1) (ep := d0Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := 1001590 / 10000000) (k := 0) (s := (1001590 / 10000000 : ℝ) ^ 2 / 2)
        (T := 9949967 / 10000000 - 1 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 0) (A := 1001590 / 10000000) ?_
      rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 0) (A := 1001589 / 10000000) (by norm_num) ?_) ?_
      · rw [normProj_penta]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := 1001589 / 10000000) (k := 0) (s := (1001589 / 10000000 : ℝ) ^ 2 / 2)
          (T := 9949967 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta]
      simp only [d0Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d0Ep]
      norm_num
    · rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP, d0El, d0Eu, d0Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 0))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 0)) ^ 2))
      (L := d0El 2) (U := d0Eu 2) (ap := d0Ap 2) (ep := d0Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := 21372413 / 10000000) (k := 2) (s := (21372413 / 10000000 : ℝ) ^ 2 / 2 - 2)
        (T := 1018861 / 10000000 - 1 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 0) (A := 21372413 / 10000000) ?_
      rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 0) (A := 21372412 / 10000000) (by norm_num) ?_) ?_
      · rw [normProj_penta]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := 21372412 / 10000000) (k := 2) (s := (21372412 / 10000000 : ℝ) ^ 2 / 2 - 2)
          (T := 1018861 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta]
      simp only [d0Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d0Ep]
      norm_num
    · rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP, d0El, d0Eu, d0Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 0))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 0)) ^ 2))
      (L := d0El 3) (U := d0Eu 3) (ap := d0Ap 3) (ep := d0Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := 33794513 / 10000000) (k := 5) (s := (33794513 / 10000000 : ℝ) ^ 2 / 2 - 5)
        (T := 33116 / 10000000 - 1 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 0) (A := 33794513 / 10000000) ?_
      rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 0) (A := 33794512 / 10000000) (by norm_num) ?_) ?_
      · rw [normProj_penta]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := 33794512 / 10000000) (k := 5) (s := (33794512 / 10000000 : ℝ) ^ 2 / 2 - 5)
          (T := 33116 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta]
      simp only [d0Ap]
      rw [show pentaA 3 * (pentaP 0).1 + pentaB 3 * (pentaP 0).2 - 25 / 16 = -(620551731 / 183625000) from by
        simp only [pentaA, pentaB, pentaP]
        norm_num]
      simp only [sub_self, abs_zero, d0Ep]
      norm_num
    · rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP, d0El, d0Eu, d0Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 0))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 0)) ^ 2))
      (L := d0El 4) (U := d0Eu 4) (ap := d0Ap 4) (ep := d0Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := 21114088 / 10000000) (k := 2) (s := (21114088 / 10000000 : ℝ) ^ 2 / 2 - 2)
        (T := 1076335 / 10000000 - 1 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 0) (A := 21114088 / 10000000) ?_
      rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 0) (A := 21114087 / 10000000) (by norm_num) ?_) ?_
      · rw [normProj_penta]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := 21114087 / 10000000) (k := 2) (s := (21114087 / 10000000 : ℝ) ^ 2 / 2 - 2)
          (T := 1076335 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta]
      simp only [d0Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d0Ep]
      norm_num
    · rw [normProj_penta]
      simp only [pentaA, pentaB, pentaP, d0El, d0Eu, d0Ep]
      norm_num

theorem d0 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 0) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 0) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 0)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 0) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d0Hi) (ap := d0Ap) (ep := d0Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d0_hhi ?_ ?_ ?_ d0_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d0Hi, d0Eu, d0El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d0Hi, d0Eu, d0El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d0Hi, d0Eu, d0El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d0Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d0Ap, d0El, d0Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d0Ep]
    norm_num
  · norm_num

end GmmModes
