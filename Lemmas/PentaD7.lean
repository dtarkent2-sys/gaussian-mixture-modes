module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d7Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 6280560 / 10000000
  | 1 => 78833 / 10000000
  | 2 => 77342 / 10000000
  | 3 => 6223451 / 10000000
  | _ => 9381776 / 10000000

noncomputable def d7El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 6280559 / 10000000
  | 1 => 78832 / 10000000
  | 2 => 77341 / 10000000
  | 3 => 6223449 / 10000000
  | _ => 9381774 / 10000000

noncomputable def d7Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1 / 10000000
  | 1 => 4 / 10000000
  | 2 => 4 / 10000000
  | 3 => 2 / 10000000
  | _ => 1 / 10000000

noncomputable def d7Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 7).1 + pentaB i * (pentaP 7).2 - 25 / 16) *
    ((d7El i + d7Eu i) / 2)

noncomputable def d7Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((9644958 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d7El 0 * (1 - ((9644958 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 1 => (((31122370 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d7Eu 1 * (1 / (1 - ((31122370 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 2 => (((31183667 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d7Eu 2 * (1 / (1 - ((31183667 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 3 => (((9739207 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d7El 3 * (1 - ((9739207 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | _ => (((3572566 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d7El 4 * (1 - ((3572566 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))

theorem d7_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 7) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d7Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_near_of_hi (S := pentaS 0) (p := pentaP 7) (r := 1 / 200)
      (A := (9644958 / 10000000 : ℝ)) (w := (9644958 / 10000000 : ℝ) + 1 / 200) (t := (9644958 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d7El 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (9644958 / 10000000 : ℝ)) (k := 0) (s := (9644958 / 10000000 : ℝ) ^ 2 / 2) (T := 6280559 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d7Hi, d7Eu, d7El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 1) (p := pentaP 7) (r := 1 / 200)
      (A := (31122370 / 10000000 : ℝ)) (w := (31122370 / 10000000 : ℝ) - 1 / 200) (s := (31122370 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d7Eu 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (31122370 / 10000000 : ℝ)) (k := 4) (s := (31122370 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 78833 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d7Hi, d7Eu, d7El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 2) (p := pentaP 7) (r := 1 / 200)
      (A := (31183667 / 10000000 : ℝ)) (w := (31183667 / 10000000 : ℝ) - 1 / 200) (s := (31183667 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d7Eu 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (31183667 / 10000000 : ℝ)) (k := 4) (s := (31183667 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77342 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d7Hi, d7Eu, d7El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 3) (p := pentaP 7) (r := 1 / 200)
      (A := (9739207 / 10000000 : ℝ)) (w := (9739207 / 10000000 : ℝ) + 1 / 200) (t := (9739207 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d7El 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (9739207 / 10000000 : ℝ)) (k := 0) (s := (9739207 / 10000000 : ℝ) ^ 2 / 2) (T := 6223449 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d7Hi, d7Eu, d7El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 4) (p := pentaP 7) (r := 1 / 200)
      (A := (3572566 / 10000000 : ℝ)) (w := (3572566 / 10000000 : ℝ) + 1 / 200) (t := (3572566 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d7El 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (3572566 / 10000000 : ℝ)) (k := 0) (s := (3572566 / 10000000 : ℝ) ^ 2 / 2) (T := 9381774 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d7Hi, d7Eu, d7El]
      norm_num

theorem d7_hap : ∀ i, |normProj (pentaS i) (pentaP 7) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 7)) ^ 2) - d7Ap i| ≤ d7Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 7))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 7)) ^ 2))
      (L := d7El 0) (U := d7Eu 0) (ap := d7Ap 0) (ep := d7Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (9644958 / 10000000 : ℝ)) (k := 0) (s := (9644958 / 10000000 : ℝ) ^ 2 / 2) (T := 6280559 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 7) (A := (9644958 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 7) (A := (9644957 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (9644957 / 10000000 : ℝ)) (k := 0) (s := (9644957 / 10000000 : ℝ) ^ 2 / 2) (T := 6280560 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d7Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d7Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d7El, d7Eu, d7Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 7))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 7)) ^ 2))
      (L := d7El 1) (U := d7Eu 1) (ap := d7Ap 1) (ep := d7Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (31122371 / 10000000 : ℝ)) (k := 4) (s := (31122371 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 78832 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 7) (A := (31122371 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 7) (A := (31122370 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (31122370 / 10000000 : ℝ)) (k := 4) (s := (31122370 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 78833 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d7Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d7Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d7El, d7Eu, d7Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 7))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 7)) ^ 2))
      (L := d7El 2) (U := d7Eu 2) (ap := d7Ap 2) (ep := d7Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (31183668 / 10000000 : ℝ)) (k := 4) (s := (31183668 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77341 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 7) (A := (31183668 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 7) (A := (31183667 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (31183667 / 10000000 : ℝ)) (k := 4) (s := (31183667 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 77342 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d7Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d7Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d7El, d7Eu, d7Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 7))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 7)) ^ 2))
      (L := d7El 3) (U := d7Eu 3) (ap := d7Ap 3) (ep := d7Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (9739207 / 10000000 : ℝ)) (k := 0) (s := (9739207 / 10000000 : ℝ) ^ 2 / 2) (T := 6223449 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 7) (A := (9739207 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 7) (A := (9739206 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (9739206 / 10000000 : ℝ)) (k := 0) (s := (9739206 / 10000000 : ℝ) ^ 2 / 2) (T := 6223451 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d7Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d7Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d7El, d7Eu, d7Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 7))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 7)) ^ 2))
      (L := d7El 4) (U := d7Eu 4) (ap := d7Ap 4) (ep := d7Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (3572566 / 10000000 : ℝ)) (k := 0) (s := (3572566 / 10000000 : ℝ) ^ 2 / 2) (T := 9381774 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 7) (A := (3572566 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 7) (A := (3572565 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (3572565 / 10000000 : ℝ)) (k := 0) (s := (3572565 / 10000000 : ℝ) ^ 2 / 2) (T := 9381776 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d7Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d7Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d7El, d7Eu, d7Ep]
      norm_num

theorem d7 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 7) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 7) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 7)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 7) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d7Hi) (ap := d7Ap) (ep := d7Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d7_hhi ?_ ?_ ?_ d7_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d7Hi, d7Eu, d7El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d7Hi, d7Eu, d7El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d7Hi, d7Eu, d7El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d7Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d7Ap, d7El, d7Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d7Ep]
    norm_num
  · norm_num

end GmmModes
