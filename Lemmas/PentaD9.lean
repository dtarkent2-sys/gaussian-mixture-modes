module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d9Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 77871 / 10000000
  | 1 => 77907 / 10000000
  | 2 => 6257106 / 10000000
  | 3 => 9380635 / 10000000
  | _ => 6252084 / 10000000

noncomputable def d9El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 77870 / 10000000
  | 1 => 77906 / 10000000
  | 2 => 6257105 / 10000000
  | 3 => 9380634 / 10000000
  | _ => 6252083 / 10000000

noncomputable def d9Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 4 / 10000000
  | 1 => 4 / 10000000
  | 2 => 1 / 10000000
  | 3 => 1 / 10000000
  | _ => 1 / 10000000

noncomputable def d9Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 9).1 + pentaB i * (pentaP 9).2 - 25 / 16) *
    ((d9El i + d9Eu i) / 2)

noncomputable def d9Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((31161829 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d9Eu 0 * (1 / (1 - ((31161829 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 1 => (((31160311 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d9Eu 1 * (1 / (1 - ((31160311 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 2 => (((9683671 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d9El 2 * (1 - ((9683671 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 3 => (((3575968 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d9El 3 * (1 - ((3575968 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | _ => (((9691959 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d9El 4 * (1 - ((9691959 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))

theorem d9_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 9) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d9Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_far_of_lo (S := pentaS 0) (p := pentaP 9) (r := 1 / 200)
      (A := (31161829 / 10000000 : ℝ)) (w := (31161829 / 10000000 : ℝ) - 1 / 200) (s := (31161829 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d9Eu 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (31161829 / 10000000 : ℝ)) (k := 4) (s := (31161829 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77871 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d9Hi, d9Eu, d9El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 1) (p := pentaP 9) (r := 1 / 200)
      (A := (31160311 / 10000000 : ℝ)) (w := (31160311 / 10000000 : ℝ) - 1 / 200) (s := (31160311 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d9Eu 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (31160311 / 10000000 : ℝ)) (k := 4) (s := (31160311 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77907 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d9Hi, d9Eu, d9El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 2) (p := pentaP 9) (r := 1 / 200)
      (A := (9683671 / 10000000 : ℝ)) (w := (9683671 / 10000000 : ℝ) + 1 / 200) (t := (9683671 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d9El 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (9683671 / 10000000 : ℝ)) (k := 0) (s := (9683671 / 10000000 : ℝ) ^ 2 / 2) (T := 6257105 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d9Hi, d9Eu, d9El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 3) (p := pentaP 9) (r := 1 / 200)
      (A := (3575968 / 10000000 : ℝ)) (w := (3575968 / 10000000 : ℝ) + 1 / 200) (t := (3575968 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d9El 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (3575968 / 10000000 : ℝ)) (k := 0) (s := (3575968 / 10000000 : ℝ) ^ 2 / 2) (T := 9380634 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d9Hi, d9Eu, d9El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 4) (p := pentaP 9) (r := 1 / 200)
      (A := (9691959 / 10000000 : ℝ)) (w := (9691959 / 10000000 : ℝ) + 1 / 200) (t := (9691959 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d9El 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (9691959 / 10000000 : ℝ)) (k := 0) (s := (9691959 / 10000000 : ℝ) ^ 2 / 2) (T := 6252083 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d9Hi, d9Eu, d9El]
      norm_num

theorem d9_hap : ∀ i, |normProj (pentaS i) (pentaP 9) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 9)) ^ 2) - d9Ap i| ≤ d9Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 9))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 9)) ^ 2))
      (L := d9El 0) (U := d9Eu 0) (ap := d9Ap 0) (ep := d9Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (31161830 / 10000000 : ℝ)) (k := 4) (s := (31161830 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77870 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 9) (A := (31161830 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 9) (A := (31161829 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (31161829 / 10000000 : ℝ)) (k := 4) (s := (31161829 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77871 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d9Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d9Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d9El, d9Eu, d9Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 9))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 9)) ^ 2))
      (L := d9El 1) (U := d9Eu 1) (ap := d9Ap 1) (ep := d9Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (31160312 / 10000000 : ℝ)) (k := 4) (s := (31160312 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77906 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 9) (A := (31160312 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 9) (A := (31160311 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (31160311 / 10000000 : ℝ)) (k := 4) (s := (31160311 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77907 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d9Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d9Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d9El, d9Eu, d9Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 9))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 9)) ^ 2))
      (L := d9El 2) (U := d9Eu 2) (ap := d9Ap 2) (ep := d9Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (9683671 / 10000000 : ℝ)) (k := 0) (s := (9683671 / 10000000 : ℝ) ^ 2 / 2) (T := 6257105 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 9) (A := (9683671 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 9) (A := (9683670 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (9683670 / 10000000 : ℝ)) (k := 0) (s := (9683670 / 10000000 : ℝ) ^ 2 / 2) (T := 6257106 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d9Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d9Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d9El, d9Eu, d9Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 9))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 9)) ^ 2))
      (L := d9El 3) (U := d9Eu 3) (ap := d9Ap 3) (ep := d9Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (3575968 / 10000000 : ℝ)) (k := 0) (s := (3575968 / 10000000 : ℝ) ^ 2 / 2) (T := 9380634 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 9) (A := (3575968 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 9) (A := (3575967 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (3575967 / 10000000 : ℝ)) (k := 0) (s := (3575967 / 10000000 : ℝ) ^ 2 / 2) (T := 9380635 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d9Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d9Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d9El, d9Eu, d9Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 9))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 9)) ^ 2))
      (L := d9El 4) (U := d9Eu 4) (ap := d9Ap 4) (ep := d9Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (9691959 / 10000000 : ℝ)) (k := 0) (s := (9691959 / 10000000 : ℝ) ^ 2 / 2) (T := 6252083 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 9) (A := (9691959 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 9) (A := (9691958 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (9691958 / 10000000 : ℝ)) (k := 0) (s := (9691958 / 10000000 : ℝ) ^ 2 / 2) (T := 6252084 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d9Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d9Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d9El, d9Eu, d9Ep]
      norm_num

theorem d9 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 9) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 9) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 9)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 9) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d9Hi) (ap := d9Ap) (ep := d9Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d9_hhi ?_ ?_ ?_ d9_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d9Hi, d9Eu, d9El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d9Hi, d9Eu, d9El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d9Hi, d9Eu, d9El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d9Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d9Ap, d9El, d9Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d9Ep]
    norm_num
  · norm_num

end GmmModes
