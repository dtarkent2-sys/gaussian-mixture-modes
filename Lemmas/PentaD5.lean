module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d5Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 78959 / 10000000
  | 1 => 6282060 / 10000000
  | 2 => 9382984 / 10000000
  | 3 => 6215055 / 10000000
  | _ => 77272 / 10000000

noncomputable def d5El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 78958 / 10000000
  | 1 => 6282059 / 10000000
  | 2 => 9382982 / 10000000
  | 3 => 6215053 / 10000000
  | _ => 77271 / 10000000

noncomputable def d5Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 4 / 10000000
  | 1 => 1 / 10000000
  | 2 => 1 / 10000000
  | 3 => 2 / 10000000
  | _ => 4 / 10000000

noncomputable def d5Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 5).1 + pentaB i * (pentaP 5).2 - 25 / 16) *
    ((d5El i + d5Eu i) / 2)

noncomputable def d5Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((31117253 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d5Eu 0 * (1 / (1 - ((31117253 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 1 => (((9642482 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d5El 1 * (1 - ((9642482 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 2 => (((3568960 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d5El 2 * (1 - ((3568960 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 3 => (((9753058 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d5El 3 * (1 - ((9753058 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | _ => (((31186572 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d5Eu 4 * (1 / (1 - ((31186572 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))

theorem d5_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 5) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d5Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_far_of_lo (S := pentaS 0) (p := pentaP 5) (r := 1 / 200)
      (A := (31117253 / 10000000 : ℝ)) (w := (31117253 / 10000000 : ℝ) - 1 / 200) (s := (31117253 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d5Eu 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (31117253 / 10000000 : ℝ)) (k := 4) (s := (31117253 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 78959 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d5Hi, d5Eu, d5El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 1) (p := pentaP 5) (r := 1 / 200)
      (A := (9642482 / 10000000 : ℝ)) (w := (9642482 / 10000000 : ℝ) + 1 / 200) (t := (9642482 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d5El 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (9642482 / 10000000 : ℝ)) (k := 0) (s := (9642482 / 10000000 : ℝ) ^ 2 / 2) (T := 6282059 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d5Hi, d5Eu, d5El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 2) (p := pentaP 5) (r := 1 / 200)
      (A := (3568960 / 10000000 : ℝ)) (w := (3568960 / 10000000 : ℝ) + 1 / 200) (t := (3568960 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d5El 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (3568960 / 10000000 : ℝ)) (k := 0) (s := (3568960 / 10000000 : ℝ) ^ 2 / 2) (T := 9382982 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d5Hi, d5Eu, d5El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 3) (p := pentaP 5) (r := 1 / 200)
      (A := (9753058 / 10000000 : ℝ)) (w := (9753058 / 10000000 : ℝ) + 1 / 200) (t := (9753058 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d5El 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (9753058 / 10000000 : ℝ)) (k := 0) (s := (9753058 / 10000000 : ℝ) ^ 2 / 2) (T := 6215053 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d5Hi, d5Eu, d5El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 4) (p := pentaP 5) (r := 1 / 200)
      (A := (31186572 / 10000000 : ℝ)) (w := (31186572 / 10000000 : ℝ) - 1 / 200) (s := (31186572 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d5Eu 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (31186572 / 10000000 : ℝ)) (k := 4) (s := (31186572 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77272 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d5Hi, d5Eu, d5El]
      norm_num

theorem d5_hap : ∀ i, |normProj (pentaS i) (pentaP 5) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 5)) ^ 2) - d5Ap i| ≤ d5Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 5))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 5)) ^ 2))
      (L := d5El 0) (U := d5Eu 0) (ap := d5Ap 0) (ep := d5Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (31117254 / 10000000 : ℝ)) (k := 4) (s := (31117254 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 78958 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 5) (A := (31117254 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 5) (A := (31117253 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (31117253 / 10000000 : ℝ)) (k := 4) (s := (31117253 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 78959 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d5Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d5Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d5El, d5Eu, d5Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 5))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 5)) ^ 2))
      (L := d5El 1) (U := d5Eu 1) (ap := d5Ap 1) (ep := d5Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (9642482 / 10000000 : ℝ)) (k := 0) (s := (9642482 / 10000000 : ℝ) ^ 2 / 2) (T := 6282059 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 5) (A := (9642482 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 5) (A := (9642481 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (9642481 / 10000000 : ℝ)) (k := 0) (s := (9642481 / 10000000 : ℝ) ^ 2 / 2) (T := 6282060 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d5Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d5Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d5El, d5Eu, d5Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 5))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 5)) ^ 2))
      (L := d5El 2) (U := d5Eu 2) (ap := d5Ap 2) (ep := d5Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (3568960 / 10000000 : ℝ)) (k := 0) (s := (3568960 / 10000000 : ℝ) ^ 2 / 2) (T := 9382982 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 5) (A := (3568960 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 5) (A := (3568959 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (3568959 / 10000000 : ℝ)) (k := 0) (s := (3568959 / 10000000 : ℝ) ^ 2 / 2) (T := 9382984 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d5Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d5Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d5El, d5Eu, d5Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 5))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 5)) ^ 2))
      (L := d5El 3) (U := d5Eu 3) (ap := d5Ap 3) (ep := d5Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (9753058 / 10000000 : ℝ)) (k := 0) (s := (9753058 / 10000000 : ℝ) ^ 2 / 2) (T := 6215053 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 5) (A := (9753058 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 5) (A := (9753057 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (9753057 / 10000000 : ℝ)) (k := 0) (s := (9753057 / 10000000 : ℝ) ^ 2 / 2) (T := 6215055 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d5Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d5Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d5El, d5Eu, d5Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 5))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 5)) ^ 2))
      (L := d5El 4) (U := d5Eu 4) (ap := d5Ap 4) (ep := d5Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (31186573 / 10000000 : ℝ)) (k := 4) (s := (31186573 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77271 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 5) (A := (31186573 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 5) (A := (31186572 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (31186572 / 10000000 : ℝ)) (k := 4) (s := (31186572 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77272 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d5Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d5Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d5El, d5Eu, d5Ep]
      norm_num

theorem d5 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 5) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 5) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 5)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 5) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d5Hi) (ap := d5Ap) (ep := d5Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d5_hhi ?_ ?_ ?_ d5_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d5Hi, d5Eu, d5El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d5Hi, d5Eu, d5El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d5Hi, d5Eu, d5El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d5Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d5Ap, d5El, d5Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d5Ep]
    norm_num
  · norm_num

end GmmModes
