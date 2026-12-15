module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d14Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 2 / 10000000
  | 1 => 9998945 / 10000000
  | 2 => 26004 / 10000000
  | 3 => 9998945 / 10000000
  | _ => 2 / 10000000

noncomputable def d14El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1 / 10000000
  | 1 => 9998944 / 10000000
  | 2 => 26003 / 10000000
  | 3 => 9998944 / 10000000
  | _ => 1 / 10000000

noncomputable def d14Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 6 / 10000000
  | 1 => 1 / 10000000
  | 2 => 4 / 10000000
  | 3 => 1 / 10000000
  | _ => 6 / 10000000

noncomputable def d14Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 14).1 + pentaB i * (pentaP 14).2 - 25 / 16) *
    ((d14El i + d14Eu i) / 2)

noncomputable def d14Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((56174186 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d14Eu 0 * (1 / (1 - ((56174186 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 1 => (((145293 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d14El 1 * (1 - ((145293 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 2 => (((34502454 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d14Eu 2 * (1 / (1 - ((34502454 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 3 => (((145314 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d14El 3 * (1 - ((145314 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | _ => (((56176738 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d14Eu 4 * (1 / (1 - ((56176738 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))

theorem d14_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 14) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d14Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_far_of_lo (S := pentaS 0) (p := pentaP 14) (r := 1 / 200)
      (A := (56174186 / 10000000 : ℝ)) (w := (56174186 / 10000000 : ℝ) - 1 / 200) (s := (56174186 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d14Eu 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (56174186 / 10000000 : ℝ)) (k := 15) (s := (56174186 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d14Hi, d14Eu, d14El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 1) (p := pentaP 14) (r := 1 / 200)
      (A := (145293 / 10000000 : ℝ)) (w := (145293 / 10000000 : ℝ) + 1 / 200) (t := (145293 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d14El 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (145293 / 10000000 : ℝ)) (k := 0) (s := (145293 / 10000000 : ℝ) ^ 2 / 2) (T := 9998944 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d14Hi, d14Eu, d14El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 2) (p := pentaP 14) (r := 1 / 200)
      (A := (34502454 / 10000000 : ℝ)) (w := (34502454 / 10000000 : ℝ) - 1 / 200) (s := (34502454 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d14Eu 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (34502454 / 10000000 : ℝ)) (k := 5) (s := (34502454 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26004 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d14Hi, d14Eu, d14El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 3) (p := pentaP 14) (r := 1 / 200)
      (A := (145314 / 10000000 : ℝ)) (w := (145314 / 10000000 : ℝ) + 1 / 200) (t := (145314 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d14El 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (145314 / 10000000 : ℝ)) (k := 0) (s := (145314 / 10000000 : ℝ) ^ 2 / 2) (T := 9998944 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d14Hi, d14Eu, d14El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 4) (p := pentaP 14) (r := 1 / 200)
      (A := (56176738 / 10000000 : ℝ)) (w := (56176738 / 10000000 : ℝ) - 1 / 200) (s := (56176738 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d14Eu 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (56176738 / 10000000 : ℝ)) (k := 15) (s := (56176738 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d14Hi, d14Eu, d14El]
      norm_num

theorem d14_hap : ∀ i, |normProj (pentaS i) (pentaP 14) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 14)) ^ 2) - d14Ap i| ≤ d14Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 14))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 14)) ^ 2))
      (L := d14El 0) (U := d14Eu 0) (ap := d14Ap 0) (ep := d14Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (56174187 / 10000000 : ℝ)) (k := 15) (s := (56174187 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 1 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 14) (A := (56174187 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 14) (A := (56174186 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (56174186 / 10000000 : ℝ)) (k := 15) (s := (56174186 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d14Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d14Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d14El, d14Eu, d14Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 14))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 14)) ^ 2))
      (L := d14El 1) (U := d14Eu 1) (ap := d14Ap 1) (ep := d14Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (145293 / 10000000 : ℝ)) (k := 0) (s := (145293 / 10000000 : ℝ) ^ 2 / 2) (T := 9998944 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 14) (A := (145293 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 14) (A := (145292 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (145292 / 10000000 : ℝ)) (k := 0) (s := (145292 / 10000000 : ℝ) ^ 2 / 2) (T := 9998945 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d14Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d14Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d14El, d14Eu, d14Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 14))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 14)) ^ 2))
      (L := d14El 2) (U := d14Eu 2) (ap := d14Ap 2) (ep := d14Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (34502455 / 10000000 : ℝ)) (k := 5) (s := (34502455 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26003 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 14) (A := (34502455 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 14) (A := (34502454 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (34502454 / 10000000 : ℝ)) (k := 5) (s := (34502454 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26004 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d14Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d14Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d14El, d14Eu, d14Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 14))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 14)) ^ 2))
      (L := d14El 3) (U := d14Eu 3) (ap := d14Ap 3) (ep := d14Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (145314 / 10000000 : ℝ)) (k := 0) (s := (145314 / 10000000 : ℝ) ^ 2 / 2) (T := 9998944 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 14) (A := (145314 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 14) (A := (145313 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (145313 / 10000000 : ℝ)) (k := 0) (s := (145313 / 10000000 : ℝ) ^ 2 / 2) (T := 9998945 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d14Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d14Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d14El, d14Eu, d14Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 14))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 14)) ^ 2))
      (L := d14El 4) (U := d14Eu 4) (ap := d14Ap 4) (ep := d14Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (56176739 / 10000000 : ℝ)) (k := 15) (s := (56176739 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 1 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 14) (A := (56176739 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 14) (A := (56176738 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (56176738 / 10000000 : ℝ)) (k := 15) (s := (56176738 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d14Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d14Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d14El, d14Eu, d14Ep]
      norm_num

theorem d14 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 14) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 14) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 14)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 14) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d14Hi) (ap := d14Ap) (ep := d14Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d14_hhi ?_ ?_ ?_ d14_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d14Hi, d14Eu, d14El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d14Hi, d14Eu, d14El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d14Hi, d14Eu, d14El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d14Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d14Ap, d14El, d14Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d14Ep]
    norm_num
  · norm_num

end GmmModes
