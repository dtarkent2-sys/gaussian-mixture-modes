module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d11Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 26482 / 10000000
  | 1 => 9998911 / 10000000
  | 2 => 2 / 10000000
  | 3 => 2 / 10000000
  | _ => 9998911 / 10000000

noncomputable def d11El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 26481 / 10000000
  | 1 => 9998910 / 10000000
  | 2 => 1 / 10000000
  | 3 => 1 / 10000000
  | _ => 9998910 / 10000000

noncomputable def d11Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 4 / 10000000
  | 1 => 1 / 10000000
  | 2 => 6 / 10000000
  | 3 => 6 / 10000000
  | _ => 1 / 10000000

noncomputable def d11Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 11).1 + pentaB i * (pentaP 11).2 - 25 / 16) *
    ((d11El i + d11Eu i) / 2)

noncomputable def d11Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((34449675 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d11Eu 0 * (1 / (1 - ((34449675 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 1 => (((147632 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d11El 1 * (1 - ((147632 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 2 => (((56150529 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d11Eu 2 * (1 / (1 - ((56150529 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 3 => (((56125377 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d11Eu 3 * (1 / (1 - ((56125377 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | _ => (((147598 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d11El 4 * (1 - ((147598 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))

theorem d11_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 11) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d11Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_far_of_lo (S := pentaS 0) (p := pentaP 11) (r := 1 / 200)
      (A := (34449675 / 10000000 : ℝ)) (w := (34449675 / 10000000 : ℝ) - 1 / 200) (s := (34449675 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d11Eu 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (34449675 / 10000000 : ℝ)) (k := 5) (s := (34449675 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26482 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d11Hi, d11Eu, d11El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 1) (p := pentaP 11) (r := 1 / 200)
      (A := (147632 / 10000000 : ℝ)) (w := (147632 / 10000000 : ℝ) + 1 / 200) (t := (147632 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d11El 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (147632 / 10000000 : ℝ)) (k := 0) (s := (147632 / 10000000 : ℝ) ^ 2 / 2) (T := 9998910 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d11Hi, d11Eu, d11El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 2) (p := pentaP 11) (r := 1 / 200)
      (A := (56150529 / 10000000 : ℝ)) (w := (56150529 / 10000000 : ℝ) - 1 / 200) (s := (56150529 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d11Eu 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (56150529 / 10000000 : ℝ)) (k := 15) (s := (56150529 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d11Hi, d11Eu, d11El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 3) (p := pentaP 11) (r := 1 / 200)
      (A := (56125377 / 10000000 : ℝ)) (w := (56125377 / 10000000 : ℝ) - 1 / 200) (s := (56125377 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d11Eu 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (56125377 / 10000000 : ℝ)) (k := 15) (s := (56125377 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d11Hi, d11Eu, d11El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 4) (p := pentaP 11) (r := 1 / 200)
      (A := (147598 / 10000000 : ℝ)) (w := (147598 / 10000000 : ℝ) + 1 / 200) (t := (147598 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d11El 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (147598 / 10000000 : ℝ)) (k := 0) (s := (147598 / 10000000 : ℝ) ^ 2 / 2) (T := 9998910 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d11Hi, d11Eu, d11El]
      norm_num

theorem d11_hap : ∀ i, |normProj (pentaS i) (pentaP 11) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 11)) ^ 2) - d11Ap i| ≤ d11Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 11))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 11)) ^ 2))
      (L := d11El 0) (U := d11Eu 0) (ap := d11Ap 0) (ep := d11Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (34449676 / 10000000 : ℝ)) (k := 5) (s := (34449676 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26481 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 11) (A := (34449676 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 11) (A := (34449675 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (34449675 / 10000000 : ℝ)) (k := 5) (s := (34449675 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 26482 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d11Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d11Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d11El, d11Eu, d11Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 11))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 11)) ^ 2))
      (L := d11El 1) (U := d11Eu 1) (ap := d11Ap 1) (ep := d11Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (147632 / 10000000 : ℝ)) (k := 0) (s := (147632 / 10000000 : ℝ) ^ 2 / 2) (T := 9998910 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 11) (A := (147632 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 11) (A := (147631 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (147631 / 10000000 : ℝ)) (k := 0) (s := (147631 / 10000000 : ℝ) ^ 2 / 2) (T := 9998911 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d11Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d11Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d11El, d11Eu, d11Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 11))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 11)) ^ 2))
      (L := d11El 2) (U := d11Eu 2) (ap := d11Ap 2) (ep := d11Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (56150530 / 10000000 : ℝ)) (k := 15) (s := (56150530 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 1 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 11) (A := (56150530 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 11) (A := (56150529 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (56150529 / 10000000 : ℝ)) (k := 15) (s := (56150529 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d11Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d11Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d11El, d11Eu, d11Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 11))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 11)) ^ 2))
      (L := d11El 3) (U := d11Eu 3) (ap := d11Ap 3) (ep := d11Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (56125378 / 10000000 : ℝ)) (k := 15) (s := (56125378 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 1 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 11) (A := (56125378 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 11) (A := (56125377 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (56125377 / 10000000 : ℝ)) (k := 15) (s := (56125377 / 10000000 : ℝ) ^ 2 / 2 - 15) (T := 2 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d11Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d11Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d11El, d11Eu, d11Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 11))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 11)) ^ 2))
      (L := d11El 4) (U := d11Eu 4) (ap := d11Ap 4) (ep := d11Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (147598 / 10000000 : ℝ)) (k := 0) (s := (147598 / 10000000 : ℝ) ^ 2 / 2) (T := 9998910 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 11) (A := (147598 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 11) (A := (147597 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (147597 / 10000000 : ℝ)) (k := 0) (s := (147597 / 10000000 : ℝ) ^ 2 / 2) (T := 9998911 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d11Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d11Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d11El, d11Eu, d11Ep]
      norm_num

theorem d11 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 11) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 11) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 11)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 11) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d11Hi) (ap := d11Ap) (ep := d11Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d11_hhi ?_ ?_ ?_ d11_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d11Hi, d11Eu, d11El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d11Hi, d11Eu, d11El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d11Hi, d11Eu, d11El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d11Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d11Ap, d11El, d11Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d11Ep]
    norm_num
  · norm_num

end GmmModes
