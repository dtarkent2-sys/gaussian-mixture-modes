module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d2Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 33112 / 10000000
  | 1 => 973963 / 10000000
  | 2 => 9936252 / 10000000
  | 3 => 9974236 / 10000000
  | _ => 1125898 / 10000000

noncomputable def d2El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 33111 / 10000000
  | 1 => 973962 / 10000000
  | 2 => 9936251 / 10000000
  | 3 => 9974235 / 10000000
  | _ => 1125896 / 10000000

noncomputable def d2Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 4 / 10000000
  | 1 => 3 / 10000000
  | 2 => 1 / 10000000
  | 3 => 1 / 10000000
  | _ => 5 / 10000000

noncomputable def d2Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 2).1 + pentaB i * (pentaP 2).2 - 25 / 16) *
    ((d2El i + d2Eu i) / 2)

noncomputable def d2Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((33794859 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d2Eu 0 * (1 / (1 - ((33794859 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 1 => (((21582248 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d2Eu 1 * (1 / (1 - ((21582248 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 2 => (((1130950 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d2El 2 * (1 - ((1130950 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 3 => (((718306 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d2El 3 * (1 - ((718306 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | _ => (((20899784 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d2Eu 4 * (1 / (1 - ((20899784 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))

theorem d2_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 2) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d2Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_far_of_lo (S := pentaS 0) (p := pentaP 2) (r := 1 / 200)
      (A := (33794859 / 10000000 : ℝ)) (w := (33794859 / 10000000 : ℝ) - 1 / 200) (s := (33794859 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d2Eu 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (33794859 / 10000000 : ℝ)) (k := 5) (s := (33794859 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33112 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d2Hi, d2Eu, d2El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 1) (p := pentaP 2) (r := 1 / 200)
      (A := (21582248 / 10000000 : ℝ)) (w := (21582248 / 10000000 : ℝ) - 1 / 200) (s := (21582248 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d2Eu 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (21582248 / 10000000 : ℝ)) (k := 2) (s := (21582248 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 973963 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d2Hi, d2Eu, d2El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 2) (p := pentaP 2) (r := 1 / 200)
      (A := (1130950 / 10000000 : ℝ)) (w := (1130950 / 10000000 : ℝ) + 1 / 200) (t := (1130950 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d2El 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (1130950 / 10000000 : ℝ)) (k := 0) (s := (1130950 / 10000000 : ℝ) ^ 2 / 2) (T := 9936251 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d2Hi, d2Eu, d2El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 3) (p := pentaP 2) (r := 1 / 200)
      (A := (718306 / 10000000 : ℝ)) (w := (718306 / 10000000 : ℝ) + 1 / 200) (t := (718306 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d2El 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (718306 / 10000000 : ℝ)) (k := 0) (s := (718306 / 10000000 : ℝ) ^ 2 / 2) (T := 9974235 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d2Hi, d2Eu, d2El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 4) (p := pentaP 2) (r := 1 / 200)
      (A := (20899784 / 10000000 : ℝ)) (w := (20899784 / 10000000 : ℝ) - 1 / 200) (s := (20899784 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d2Eu 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (20899784 / 10000000 : ℝ)) (k := 2) (s := (20899784 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1125898 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d2Hi, d2Eu, d2El]
      norm_num

theorem d2_hap : ∀ i, |normProj (pentaS i) (pentaP 2) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 2)) ^ 2) - d2Ap i| ≤ d2Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 2))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 2)) ^ 2))
      (L := d2El 0) (U := d2Eu 0) (ap := d2Ap 0) (ep := d2Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (33794860 / 10000000 : ℝ)) (k := 5) (s := (33794860 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33111 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 2) (A := (33794860 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 2) (A := (33794859 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (33794859 / 10000000 : ℝ)) (k := 5) (s := (33794859 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33112 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d2Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d2Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d2El, d2Eu, d2Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 2))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 2)) ^ 2))
      (L := d2El 1) (U := d2Eu 1) (ap := d2Ap 1) (ep := d2Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (21582249 / 10000000 : ℝ)) (k := 2) (s := (21582249 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 973962 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 2) (A := (21582249 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 2) (A := (21582248 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (21582248 / 10000000 : ℝ)) (k := 2) (s := (21582248 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 973963 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d2Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d2Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d2El, d2Eu, d2Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 2))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 2)) ^ 2))
      (L := d2El 2) (U := d2Eu 2) (ap := d2Ap 2) (ep := d2Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (1130950 / 10000000 : ℝ)) (k := 0) (s := (1130950 / 10000000 : ℝ) ^ 2 / 2) (T := 9936251 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 2) (A := (1130950 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 2) (A := (1130949 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (1130949 / 10000000 : ℝ)) (k := 0) (s := (1130949 / 10000000 : ℝ) ^ 2 / 2) (T := 9936252 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d2Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d2Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d2El, d2Eu, d2Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 2))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 2)) ^ 2))
      (L := d2El 3) (U := d2Eu 3) (ap := d2Ap 3) (ep := d2Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (718306 / 10000000 : ℝ)) (k := 0) (s := (718306 / 10000000 : ℝ) ^ 2 / 2) (T := 9974235 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 2) (A := (718306 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 2) (A := (718305 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (718305 / 10000000 : ℝ)) (k := 0) (s := (718305 / 10000000 : ℝ) ^ 2 / 2) (T := 9974236 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d2Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d2Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d2El, d2Eu, d2Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 2))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 2)) ^ 2))
      (L := d2El 4) (U := d2Eu 4) (ap := d2Ap 4) (ep := d2Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (20899785 / 10000000 : ℝ)) (k := 2) (s := (20899785 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1125896 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 2) (A := (20899785 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 2) (A := (20899784 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (20899784 / 10000000 : ℝ)) (k := 2) (s := (20899784 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1125898 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d2Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d2Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d2El, d2Eu, d2Ep]
      norm_num

theorem d2 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 2) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 2) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 2)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 2) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d2Hi) (ap := d2Ap) (ep := d2Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d2_hhi ?_ ?_ ?_ d2_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d2Hi, d2Eu, d2El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d2Hi, d2Eu, d2El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d2Hi, d2Eu, d2El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d2Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d2Ap, d2El, d2Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d2Ep]
    norm_num
  · norm_num

end GmmModes
