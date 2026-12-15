module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d4Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1070342 / 10000000
  | 1 => 9962932 / 10000000
  | 2 => 9951636 / 10000000
  | 3 => 1025086 / 10000000
  | _ => 33043 / 10000000

noncomputable def d4El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1070340 / 10000000
  | 1 => 9962931 / 10000000
  | 2 => 9951635 / 10000000
  | 3 => 1025085 / 10000000
  | _ => 33042 / 10000000

noncomputable def d4Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 5 / 10000000
  | 1 => 1 / 10000000
  | 2 => 1 / 10000000
  | 3 => 3 / 10000000
  | _ => 4 / 10000000

noncomputable def d4Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 4).1 + pentaB i * (pentaP 4).2 - 25 / 16) *
    ((d4El i + d4Eu i) / 2)

noncomputable def d4Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((21140519 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d4Eu 0 * (1 / (1 - ((21140519 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 1 => (((861825 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d4El 1 * (1 - ((861825 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 2 => (((984703 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d4El 2 * (1 - ((984703 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 3 => (((21343894 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d4Eu 3 * (1 / (1 - ((21343894 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | _ => (((33801038 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d4Eu 4 * (1 / (1 - ((33801038 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))

theorem d4_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 4) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d4Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_far_of_lo (S := pentaS 0) (p := pentaP 4) (r := 1 / 200)
      (A := (21140519 / 10000000 : ℝ)) (w := (21140519 / 10000000 : ℝ) - 1 / 200) (s := (21140519 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d4Eu 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (21140519 / 10000000 : ℝ)) (k := 2) (s := (21140519 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1070342 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d4Hi, d4Eu, d4El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 1) (p := pentaP 4) (r := 1 / 200)
      (A := (861825 / 10000000 : ℝ)) (w := (861825 / 10000000 : ℝ) + 1 / 200) (t := (861825 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d4El 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (861825 / 10000000 : ℝ)) (k := 0) (s := (861825 / 10000000 : ℝ) ^ 2 / 2) (T := 9962931 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d4Hi, d4Eu, d4El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 2) (p := pentaP 4) (r := 1 / 200)
      (A := (984703 / 10000000 : ℝ)) (w := (984703 / 10000000 : ℝ) + 1 / 200) (t := (984703 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d4El 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (984703 / 10000000 : ℝ)) (k := 0) (s := (984703 / 10000000 : ℝ) ^ 2 / 2) (T := 9951635 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d4Hi, d4Eu, d4El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 3) (p := pentaP 4) (r := 1 / 200)
      (A := (21343894 / 10000000 : ℝ)) (w := (21343894 / 10000000 : ℝ) - 1 / 200) (s := (21343894 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d4Eu 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (21343894 / 10000000 : ℝ)) (k := 2) (s := (21343894 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1025086 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d4Hi, d4Eu, d4El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 4) (p := pentaP 4) (r := 1 / 200)
      (A := (33801038 / 10000000 : ℝ)) (w := (33801038 / 10000000 : ℝ) - 1 / 200) (s := (33801038 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d4Eu 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (33801038 / 10000000 : ℝ)) (k := 5) (s := (33801038 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33043 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d4Hi, d4Eu, d4El]
      norm_num

theorem d4_hap : ∀ i, |normProj (pentaS i) (pentaP 4) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 4)) ^ 2) - d4Ap i| ≤ d4Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 4))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 4)) ^ 2))
      (L := d4El 0) (U := d4Eu 0) (ap := d4Ap 0) (ep := d4Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (21140520 / 10000000 : ℝ)) (k := 2) (s := (21140520 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1070340 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 4) (A := (21140520 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 4) (A := (21140519 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (21140519 / 10000000 : ℝ)) (k := 2) (s := (21140519 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1070342 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d4Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d4Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d4El, d4Eu, d4Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 4))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 4)) ^ 2))
      (L := d4El 1) (U := d4Eu 1) (ap := d4Ap 1) (ep := d4Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (861825 / 10000000 : ℝ)) (k := 0) (s := (861825 / 10000000 : ℝ) ^ 2 / 2) (T := 9962931 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 4) (A := (861825 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 4) (A := (861824 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (861824 / 10000000 : ℝ)) (k := 0) (s := (861824 / 10000000 : ℝ) ^ 2 / 2) (T := 9962932 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d4Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d4Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d4El, d4Eu, d4Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 4))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 4)) ^ 2))
      (L := d4El 2) (U := d4Eu 2) (ap := d4Ap 2) (ep := d4Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (984703 / 10000000 : ℝ)) (k := 0) (s := (984703 / 10000000 : ℝ) ^ 2 / 2) (T := 9951635 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 4) (A := (984703 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 4) (A := (984702 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (984702 / 10000000 : ℝ)) (k := 0) (s := (984702 / 10000000 : ℝ) ^ 2 / 2) (T := 9951636 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d4Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d4Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d4El, d4Eu, d4Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 4))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 4)) ^ 2))
      (L := d4El 3) (U := d4Eu 3) (ap := d4Ap 3) (ep := d4Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (21343895 / 10000000 : ℝ)) (k := 2) (s := (21343895 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1025085 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 4) (A := (21343895 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 4) (A := (21343894 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (21343894 / 10000000 : ℝ)) (k := 2) (s := (21343894 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1025086 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d4Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d4Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d4El, d4Eu, d4Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 4))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 4)) ^ 2))
      (L := d4El 4) (U := d4Eu 4) (ap := d4Ap 4) (ep := d4Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (33801039 / 10000000 : ℝ)) (k := 5) (s := (33801039 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33042 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 4) (A := (33801039 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 4) (A := (33801038 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (33801038 / 10000000 : ℝ)) (k := 5) (s := (33801038 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33043 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d4Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d4Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d4El, d4Eu, d4Ep]
      norm_num

theorem d4 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 4) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 4) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 4)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 4) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d4Hi) (ap := d4Ap) (ep := d4Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d4_hhi ?_ ?_ ?_ d4_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d4Hi, d4Eu, d4El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d4Hi, d4Eu, d4El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d4Hi, d4Eu, d4El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d4Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d4Ap, d4El, d4Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d4Ep]
    norm_num
  · norm_num

end GmmModes
