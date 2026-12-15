module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d6Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 6201226 / 10000000
  | 1 => 9382267 / 10000000
  | 2 => 6299651 / 10000000
  | 3 => 79273 / 10000000
  | _ => 76737 / 10000000

noncomputable def d6El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 6201224 / 10000000
  | 1 => 9382265 / 10000000
  | 2 => 6299649 / 10000000
  | 3 => 79272 / 10000000
  | _ => 76736 / 10000000

noncomputable def d6Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 2 / 10000000
  | 1 => 1 / 10000000
  | 2 => 2 / 10000000
  | 3 => 4 / 10000000
  | _ => 4 / 10000000

noncomputable def d6Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 6).1 + pentaB i * (pentaP 6).2 - 25 / 16) *
    ((d6El i + d6Eu i) / 2)

noncomputable def d6Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((9775871 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d6El 0 * (1 - ((9775871 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 1 => (((3571101 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d6El 1 * (1 - ((3571101 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 2 => (((9613439 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d6El 2 * (1 - ((9613439 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 3 => (((31104495 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d6Eu 3 * (1 / (1 - ((31104495 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | _ => (((31208839 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d6Eu 4 * (1 / (1 - ((31208839 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))

theorem d6_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 6) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d6Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_near_of_hi (S := pentaS 0) (p := pentaP 6) (r := 1 / 200)
      (A := (9775871 / 10000000 : ℝ)) (w := (9775871 / 10000000 : ℝ) + 1 / 200) (t := (9775871 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d6El 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (9775871 / 10000000 : ℝ)) (k := 0) (s := (9775871 / 10000000 : ℝ) ^ 2 / 2) (T := 6201224 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d6Hi, d6Eu, d6El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 1) (p := pentaP 6) (r := 1 / 200)
      (A := (3571101 / 10000000 : ℝ)) (w := (3571101 / 10000000 : ℝ) + 1 / 200) (t := (3571101 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d6El 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (3571101 / 10000000 : ℝ)) (k := 0) (s := (3571101 / 10000000 : ℝ) ^ 2 / 2) (T := 9382265 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d6Hi, d6Eu, d6El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 2) (p := pentaP 6) (r := 1 / 200)
      (A := (9613439 / 10000000 : ℝ)) (w := (9613439 / 10000000 : ℝ) + 1 / 200) (t := (9613439 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d6El 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (9613439 / 10000000 : ℝ)) (k := 0) (s := (9613439 / 10000000 : ℝ) ^ 2 / 2) (T := 6299649 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d6Hi, d6Eu, d6El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 3) (p := pentaP 6) (r := 1 / 200)
      (A := (31104495 / 10000000 : ℝ)) (w := (31104495 / 10000000 : ℝ) - 1 / 200) (s := (31104495 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d6Eu 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (31104495 / 10000000 : ℝ)) (k := 4) (s := (31104495 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 79273 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d6Hi, d6Eu, d6El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 4) (p := pentaP 6) (r := 1 / 200)
      (A := (31208839 / 10000000 : ℝ)) (w := (31208839 / 10000000 : ℝ) - 1 / 200) (s := (31208839 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d6Eu 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (31208839 / 10000000 : ℝ)) (k := 4) (s := (31208839 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 76737 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d6Hi, d6Eu, d6El]
      norm_num

theorem d6_hap : ∀ i, |normProj (pentaS i) (pentaP 6) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 6)) ^ 2) - d6Ap i| ≤ d6Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 6))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 6)) ^ 2))
      (L := d6El 0) (U := d6Eu 0) (ap := d6Ap 0) (ep := d6Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (9775871 / 10000000 : ℝ)) (k := 0) (s := (9775871 / 10000000 : ℝ) ^ 2 / 2) (T := 6201224 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 6) (A := (9775871 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 6) (A := (9775870 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (9775870 / 10000000 : ℝ)) (k := 0) (s := (9775870 / 10000000 : ℝ) ^ 2 / 2) (T := 6201226 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d6Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d6Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d6El, d6Eu, d6Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 6))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 6)) ^ 2))
      (L := d6El 1) (U := d6Eu 1) (ap := d6Ap 1) (ep := d6Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (3571101 / 10000000 : ℝ)) (k := 0) (s := (3571101 / 10000000 : ℝ) ^ 2 / 2) (T := 9382265 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 6) (A := (3571101 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 6) (A := (3571100 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (3571100 / 10000000 : ℝ)) (k := 0) (s := (3571100 / 10000000 : ℝ) ^ 2 / 2) (T := 9382267 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d6Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d6Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d6El, d6Eu, d6Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 6))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 6)) ^ 2))
      (L := d6El 2) (U := d6Eu 2) (ap := d6Ap 2) (ep := d6Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (9613439 / 10000000 : ℝ)) (k := 0) (s := (9613439 / 10000000 : ℝ) ^ 2 / 2) (T := 6299649 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 6) (A := (9613439 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 6) (A := (9613438 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (9613438 / 10000000 : ℝ)) (k := 0) (s := (9613438 / 10000000 : ℝ) ^ 2 / 2) (T := 6299651 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d6Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d6Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d6El, d6Eu, d6Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 6))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 6)) ^ 2))
      (L := d6El 3) (U := d6Eu 3) (ap := d6Ap 3) (ep := d6Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (31104496 / 10000000 : ℝ)) (k := 4) (s := (31104496 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 79272 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 6) (A := (31104496 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 6) (A := (31104495 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (31104495 / 10000000 : ℝ)) (k := 4) (s := (31104495 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 79273 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d6Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d6Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d6El, d6Eu, d6Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 6))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 6)) ^ 2))
      (L := d6El 4) (U := d6Eu 4) (ap := d6Ap 4) (ep := d6Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (31208840 / 10000000 : ℝ)) (k := 4) (s := (31208840 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 76736 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 6) (A := (31208840 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 6) (A := (31208839 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (31208839 / 10000000 : ℝ)) (k := 4) (s := (31208839 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 76737 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d6Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d6Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d6El, d6Eu, d6Ep]
      norm_num

theorem d6 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 6) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 6) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 6)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 6) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d6Hi) (ap := d6Ap) (ep := d6Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d6_hhi ?_ ?_ ?_ d6_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d6Hi, d6Eu, d6El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d6Hi, d6Eu, d6El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d6Hi, d6Eu, d6El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d6Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d6Ap, d6El, d6Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d6Ep]
    norm_num
  · norm_num

end GmmModes
