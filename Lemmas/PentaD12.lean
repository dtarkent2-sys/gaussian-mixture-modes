module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d12Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 9998916 / 10000000
  | 1 => 2 / 10000000
  | 2 => 2 / 10000000
  | 3 => 9998916 / 10000000
  | _ => 26411 / 10000000

noncomputable def d12El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 9998915 / 10000000
  | 1 => 1 / 10000000
  | 2 => 1 / 10000000
  | 3 => 9998915 / 10000000
  | _ => 26410 / 10000000

noncomputable def d12Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1 / 10000000
  | 1 => 6 / 10000000
  | 2 => 6 / 10000000
  | 3 => 1 / 10000000
  | _ => 4 / 10000000

noncomputable def d12Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 12).1 + pentaB i * (pentaP 12).2 - 25 / 16) *
    ((d12El i + d12Eu i) / 2)

noncomputable def d12Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((147267 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d12El 0 * (1 - ((147267 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 1 => (((56130373 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d12Eu 1 * (1 / (1 - ((56130373 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 2 => (((56138275 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d12Eu 2 * (1 / (1 - ((56138275 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 3 => (((147282 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d12El 3 * (1 - ((147282 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | _ => (((34457414 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d12Eu 4 * (1 / (1 - ((34457414 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))

theorem d12_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 12) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d12Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_near_of_hi (S := pentaS 0) (p := pentaP 12) (r := 1 / 200)
      (A := (147267 / 10000000 : ℝ)) (w := (147267 / 10000000 : ℝ) + 1 / 200) (t := (147267 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d12El 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (147267 / 10000000 : ℝ)) (k := 0) (s := (147267 / 10000000 : ℝ) ^ 2 / 2) (T := 9998915 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d12Hi, d12Eu, d12El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 1) (p := pentaP 12) (r := 1 / 200)
      (A := (56130373 / 10000000 : ℝ)) (w := (56130373 / 10000000 : ℝ) - 1 / 200) (s := (56130373 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d12Eu 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (56130373 / 10000000 : ℝ)) (k := 15) (s := (56130373 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d12Hi, d12Eu, d12El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 2) (p := pentaP 12) (r := 1 / 200)
      (A := (56138275 / 10000000 : ℝ)) (w := (56138275 / 10000000 : ℝ) - 1 / 200) (s := (56138275 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d12Eu 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (56138275 / 10000000 : ℝ)) (k := 15) (s := (56138275 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d12Hi, d12Eu, d12El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 3) (p := pentaP 12) (r := 1 / 200)
      (A := (147282 / 10000000 : ℝ)) (w := (147282 / 10000000 : ℝ) + 1 / 200) (t := (147282 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d12El 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (147282 / 10000000 : ℝ)) (k := 0) (s := (147282 / 10000000 : ℝ) ^ 2 / 2) (T := 9998915 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d12Hi, d12Eu, d12El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 4) (p := pentaP 12) (r := 1 / 200)
      (A := (34457414 / 10000000 : ℝ)) (w := (34457414 / 10000000 : ℝ) - 1 / 200) (s := (34457414 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d12Eu 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (34457414 / 10000000 : ℝ)) (k := 5) (s := (34457414 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26411 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d12Hi, d12Eu, d12El]
      norm_num

theorem d12_hap : ∀ i, |normProj (pentaS i) (pentaP 12) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 12)) ^ 2) - d12Ap i| ≤ d12Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 12))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 12)) ^ 2))
      (L := d12El 0) (U := d12Eu 0) (ap := d12Ap 0) (ep := d12Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (147267 / 10000000 : ℝ)) (k := 0) (s := (147267 / 10000000 : ℝ) ^ 2 / 2) (T := 9998915 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 12) (A := (147267 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 12) (A := (147266 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (147266 / 10000000 : ℝ)) (k := 0) (s := (147266 / 10000000 : ℝ) ^ 2 / 2) (T := 9998916 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d12Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d12Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d12El, d12Eu, d12Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 12))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 12)) ^ 2))
      (L := d12El 1) (U := d12Eu 1) (ap := d12Ap 1) (ep := d12Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (56130374 / 10000000 : ℝ)) (k := 15) (s := (56130374 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 1 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 12) (A := (56130374 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 12) (A := (56130373 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (56130373 / 10000000 : ℝ)) (k := 15) (s := (56130373 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d12Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d12Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d12El, d12Eu, d12Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 12))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 12)) ^ 2))
      (L := d12El 2) (U := d12Eu 2) (ap := d12Ap 2) (ep := d12Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (56138276 / 10000000 : ℝ)) (k := 15) (s := (56138276 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 1 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 12) (A := (56138276 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 12) (A := (56138275 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (56138275 / 10000000 : ℝ)) (k := 15) (s := (56138275 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d12Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d12Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d12El, d12Eu, d12Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 12))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 12)) ^ 2))
      (L := d12El 3) (U := d12Eu 3) (ap := d12Ap 3) (ep := d12Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (147282 / 10000000 : ℝ)) (k := 0) (s := (147282 / 10000000 : ℝ) ^ 2 / 2) (T := 9998915 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 12) (A := (147282 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 12) (A := (147281 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (147281 / 10000000 : ℝ)) (k := 0) (s := (147281 / 10000000 : ℝ) ^ 2 / 2) (T := 9998916 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d12Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d12Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d12El, d12Eu, d12Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 12))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 12)) ^ 2))
      (L := d12El 4) (U := d12Eu 4) (ap := d12Ap 4) (ep := d12Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (34457415 / 10000000 : ℝ)) (k := 5) (s := (34457415 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26410 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 12) (A := (34457415 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 12) (A := (34457414 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (34457414 / 10000000 : ℝ)) (k := 5) (s := (34457414 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26411 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d12Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d12Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d12El, d12Eu, d12Ep]
      norm_num

theorem d12 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 12) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 12) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 12)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 12) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d12Hi) (ap := d12Ap) (ep := d12Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d12_hhi ?_ ?_ ?_ d12_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d12Hi, d12Eu, d12El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d12Hi, d12Eu, d12El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d12Hi, d12Eu, d12El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d12Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d12Ap, d12El, d12Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d12Ep]
    norm_num
  · norm_num

end GmmModes
