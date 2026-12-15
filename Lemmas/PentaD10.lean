module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d10Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 2 / 10000000
  | 1 => 2 / 10000000
  | 2 => 9998896 / 10000000
  | 3 => 26701 / 10000000
  | _ => 9998895 / 10000000

noncomputable def d10El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1 / 10000000
  | 1 => 1 / 10000000
  | 2 => 9998895 / 10000000
  | 3 => 26700 / 10000000
  | _ => 9998894 / 10000000

noncomputable def d10Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 6 / 10000000
  | 1 => 6 / 10000000
  | 2 => 1 / 10000000
  | 3 => 4 / 10000000
  | _ => 1 / 10000000

noncomputable def d10Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 10).1 + pentaB i * (pentaP 10).2 - 25 / 16) *
    ((d10El i + d10Eu i) / 2)

noncomputable def d10Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((56117844 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d10Eu 0 * (1 / (1 - ((56117844 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 1 => (((56127226 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d10Eu 1 * (1 / (1 - ((56127226 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 2 => (((148661 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d10El 2 * (1 - ((148661 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 3 => (((34425744 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d10Eu 3 * (1 / (1 - ((34425744 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | _ => (((148677 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d10El 4 * (1 - ((148677 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))

theorem d10_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 10) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d10Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_far_of_lo (S := pentaS 0) (p := pentaP 10) (r := 1 / 200)
      (A := (56117844 / 10000000 : ℝ)) (w := (56117844 / 10000000 : ℝ) - 1 / 200) (s := (56117844 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d10Eu 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (56117844 / 10000000 : ℝ)) (k := 15) (s := (56117844 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d10Hi, d10Eu, d10El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 1) (p := pentaP 10) (r := 1 / 200)
      (A := (56127226 / 10000000 : ℝ)) (w := (56127226 / 10000000 : ℝ) - 1 / 200) (s := (56127226 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d10Eu 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (56127226 / 10000000 : ℝ)) (k := 15) (s := (56127226 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d10Hi, d10Eu, d10El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 2) (p := pentaP 10) (r := 1 / 200)
      (A := (148661 / 10000000 : ℝ)) (w := (148661 / 10000000 : ℝ) + 1 / 200) (t := (148661 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d10El 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (148661 / 10000000 : ℝ)) (k := 0) (s := (148661 / 10000000 : ℝ) ^ 2 / 2) (T := 9998895 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d10Hi, d10Eu, d10El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 3) (p := pentaP 10) (r := 1 / 200)
      (A := (34425744 / 10000000 : ℝ)) (w := (34425744 / 10000000 : ℝ) - 1 / 200) (s := (34425744 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d10Eu 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (34425744 / 10000000 : ℝ)) (k := 5) (s := (34425744 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26701 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d10Hi, d10Eu, d10El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 4) (p := pentaP 10) (r := 1 / 200)
      (A := (148677 / 10000000 : ℝ)) (w := (148677 / 10000000 : ℝ) + 1 / 200) (t := (148677 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d10El 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (148677 / 10000000 : ℝ)) (k := 0) (s := (148677 / 10000000 : ℝ) ^ 2 / 2) (T := 9998894 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d10Hi, d10Eu, d10El]
      norm_num

theorem d10_hap : ∀ i, |normProj (pentaS i) (pentaP 10) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 10)) ^ 2) - d10Ap i| ≤ d10Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 10))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 10)) ^ 2))
      (L := d10El 0) (U := d10Eu 0) (ap := d10Ap 0) (ep := d10Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (56117845 / 10000000 : ℝ)) (k := 15) (s := (56117845 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 1 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 10) (A := (56117845 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 10) (A := (56117844 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (56117844 / 10000000 : ℝ)) (k := 15) (s := (56117844 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d10Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d10Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d10El, d10Eu, d10Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 10))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 10)) ^ 2))
      (L := d10El 1) (U := d10Eu 1) (ap := d10Ap 1) (ep := d10Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (56127227 / 10000000 : ℝ)) (k := 15) (s := (56127227 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 1 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 10) (A := (56127227 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 10) (A := (56127226 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (56127226 / 10000000 : ℝ)) (k := 15) (s := (56127226 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d10Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d10Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d10El, d10Eu, d10Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 10))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 10)) ^ 2))
      (L := d10El 2) (U := d10Eu 2) (ap := d10Ap 2) (ep := d10Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (148661 / 10000000 : ℝ)) (k := 0) (s := (148661 / 10000000 : ℝ) ^ 2 / 2) (T := 9998895 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 10) (A := (148661 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 10) (A := (148660 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (148660 / 10000000 : ℝ)) (k := 0) (s := (148660 / 10000000 : ℝ) ^ 2 / 2) (T := 9998896 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d10Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d10Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d10El, d10Eu, d10Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 10))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 10)) ^ 2))
      (L := d10El 3) (U := d10Eu 3) (ap := d10Ap 3) (ep := d10Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (34425745 / 10000000 : ℝ)) (k := 5) (s := (34425745 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26700 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 10) (A := (34425745 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 10) (A := (34425744 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (34425744 / 10000000 : ℝ)) (k := 5) (s := (34425744 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26701 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d10Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d10Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d10El, d10Eu, d10Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 10))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 10)) ^ 2))
      (L := d10El 4) (U := d10Eu 4) (ap := d10Ap 4) (ep := d10Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (148677 / 10000000 : ℝ)) (k := 0) (s := (148677 / 10000000 : ℝ) ^ 2 / 2) (T := 9998894 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 10) (A := (148677 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 10) (A := (148676 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (148676 / 10000000 : ℝ)) (k := 0) (s := (148676 / 10000000 : ℝ) ^ 2 / 2) (T := 9998895 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d10Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d10Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d10El, d10Eu, d10Ep]
      norm_num

theorem d10 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 10) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 10) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 10)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 10) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d10Hi) (ap := d10Ap) (ep := d10Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d10_hhi ?_ ?_ ?_ d10_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d10Hi, d10Eu, d10El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d10Hi, d10Eu, d10El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d10Hi, d10Eu, d10El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d10Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d10Ap, d10El, d10Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d10Ep]
    norm_num
  · norm_num

end GmmModes
