module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d13Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 9998929 / 10000000
  | 1 => 26221 / 10000000
  | 2 => 9998930 / 10000000
  | 3 => 2 / 10000000
  | _ => 2 / 10000000

noncomputable def d13El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 9998928 / 10000000
  | 1 => 26220 / 10000000
  | 2 => 9998929 / 10000000
  | 3 => 1 / 10000000
  | _ => 1 / 10000000

noncomputable def d13Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1 / 10000000
  | 1 => 4 / 10000000
  | 2 => 1 / 10000000
  | 3 => 6 / 10000000
  | _ => 6 / 10000000

noncomputable def d13Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 13).1 + pentaB i * (pentaP 13).2 - 25 / 16) *
    ((d13El i + d13Eu i) / 2)

noncomputable def d13Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((146383 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d13El 0 * (1 - ((146383 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 1 => (((34478368 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d13Eu 1 * (1 / (1 - ((34478368 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 2 => (((146326 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d13El 2 * (1 - ((146326 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 3 => (((56158641 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d13Eu 3 * (1 / (1 - ((56158641 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | _ => (((56169059 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d13Eu 4 * (1 / (1 - ((56169059 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))

theorem d13_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 13) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d13Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_near_of_hi (S := pentaS 0) (p := pentaP 13) (r := 1 / 200)
      (A := (146383 / 10000000 : ℝ)) (w := (146383 / 10000000 : ℝ) + 1 / 200) (t := (146383 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d13El 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (146383 / 10000000 : ℝ)) (k := 0) (s := (146383 / 10000000 : ℝ) ^ 2 / 2) (T := 9998928 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d13Hi, d13Eu, d13El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 1) (p := pentaP 13) (r := 1 / 200)
      (A := (34478368 / 10000000 : ℝ)) (w := (34478368 / 10000000 : ℝ) - 1 / 200) (s := (34478368 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d13Eu 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (34478368 / 10000000 : ℝ)) (k := 5) (s := (34478368 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26221 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d13Hi, d13Eu, d13El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 2) (p := pentaP 13) (r := 1 / 200)
      (A := (146326 / 10000000 : ℝ)) (w := (146326 / 10000000 : ℝ) + 1 / 200) (t := (146326 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d13El 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (146326 / 10000000 : ℝ)) (k := 0) (s := (146326 / 10000000 : ℝ) ^ 2 / 2) (T := 9998929 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d13Hi, d13Eu, d13El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 3) (p := pentaP 13) (r := 1 / 200)
      (A := (56158641 / 10000000 : ℝ)) (w := (56158641 / 10000000 : ℝ) - 1 / 200) (s := (56158641 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d13Eu 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (56158641 / 10000000 : ℝ)) (k := 15) (s := (56158641 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d13Hi, d13Eu, d13El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 4) (p := pentaP 13) (r := 1 / 200)
      (A := (56169059 / 10000000 : ℝ)) (w := (56169059 / 10000000 : ℝ) - 1 / 200) (s := (56169059 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d13Eu 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (56169059 / 10000000 : ℝ)) (k := 15) (s := (56169059 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d13Hi, d13Eu, d13El]
      norm_num

theorem d13_hap : ∀ i, |normProj (pentaS i) (pentaP 13) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 13)) ^ 2) - d13Ap i| ≤ d13Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 13))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 13)) ^ 2))
      (L := d13El 0) (U := d13Eu 0) (ap := d13Ap 0) (ep := d13Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (146383 / 10000000 : ℝ)) (k := 0) (s := (146383 / 10000000 : ℝ) ^ 2 / 2) (T := 9998928 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 13) (A := (146383 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 13) (A := (146382 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (146382 / 10000000 : ℝ)) (k := 0) (s := (146382 / 10000000 : ℝ) ^ 2 / 2) (T := 9998929 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d13Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d13Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d13El, d13Eu, d13Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 13))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 13)) ^ 2))
      (L := d13El 1) (U := d13Eu 1) (ap := d13Ap 1) (ep := d13Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (34478369 / 10000000 : ℝ)) (k := 5) (s := (34478369 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26220 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 13) (A := (34478369 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 13) (A := (34478368 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (34478368 / 10000000 : ℝ)) (k := 5) (s := (34478368 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26221 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d13Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d13Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d13El, d13Eu, d13Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 13))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 13)) ^ 2))
      (L := d13El 2) (U := d13Eu 2) (ap := d13Ap 2) (ep := d13Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (146326 / 10000000 : ℝ)) (k := 0) (s := (146326 / 10000000 : ℝ) ^ 2 / 2) (T := 9998929 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 13) (A := (146326 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 13) (A := (146325 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (146325 / 10000000 : ℝ)) (k := 0) (s := (146325 / 10000000 : ℝ) ^ 2 / 2) (T := 9998930 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d13Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d13Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d13El, d13Eu, d13Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 13))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 13)) ^ 2))
      (L := d13El 3) (U := d13Eu 3) (ap := d13Ap 3) (ep := d13Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (56158642 / 10000000 : ℝ)) (k := 15) (s := (56158642 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 1 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 13) (A := (56158642 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 13) (A := (56158641 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (56158641 / 10000000 : ℝ)) (k := 15) (s := (56158641 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d13Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d13Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d13El, d13Eu, d13Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 13))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 13)) ^ 2))
      (L := d13El 4) (U := d13Eu 4) (ap := d13Ap 4) (ep := d13Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (56169060 / 10000000 : ℝ)) (k := 15) (s := (56169060 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 1 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 13) (A := (56169060 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 13) (A := (56169059 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (56169059 / 10000000 : ℝ)) (k := 15) (s := (56169059 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d13Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d13Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d13El, d13Eu, d13Ep]
      norm_num

theorem d13 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 13) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 13) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 13)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 13) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d13Hi) (ap := d13Ap) (ep := d13Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d13_hhi ?_ ?_ ?_ d13_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d13Hi, d13Eu, d13El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d13Hi, d13Eu, d13El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d13Hi, d13Eu, d13El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d13Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d13Ap, d13El, d13Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d13Ep]
    norm_num
  · norm_num

end GmmModes
