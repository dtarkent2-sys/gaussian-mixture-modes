module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d3Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 9959264 / 10000000
  | 1 => 1055867 / 10000000
  | 2 => 33065 / 10000000
  | 3 => 1041414 / 10000000
  | _ => 9955662 / 10000000

noncomputable def d3El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 9959263 / 10000000
  | 1 => 1055866 / 10000000
  | 2 => 33064 / 10000000
  | 3 => 1041413 / 10000000
  | _ => 9955661 / 10000000

noncomputable def d3Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1 / 10000000
  | 1 => 3 / 10000000
  | 2 => 4 / 10000000
  | 3 => 3 / 10000000
  | _ => 1 / 10000000

noncomputable def d3Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 3).1 + pentaB i * (pentaP 3).2 - 25 / 16) *
    ((d3El i + d3Eu i) / 2)

noncomputable def d3Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((903543 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d3El 0 * (1 - ((903543 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 1 => (((21204825 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d3Eu 1 * (1 / (1 - ((21204825 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 2 => (((33799077 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d3Eu 2 * (1 / (1 - ((33799077 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 3 => (((21269724 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d3Eu 3 * (1 / (1 - ((21269724 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | _ => (((942736 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d3El 4 * (1 - ((942736 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))

theorem d3_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 3) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d3Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_near_of_hi (S := pentaS 0) (p := pentaP 3) (r := 1 / 200)
      (A := (903543 / 10000000 : ℝ)) (w := (903543 / 10000000 : ℝ) + 1 / 200) (t := (903543 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d3El 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (903543 / 10000000 : ℝ)) (k := 0) (s := (903543 / 10000000 : ℝ) ^ 2 / 2) (T := 9959263 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d3Hi, d3Eu, d3El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 1) (p := pentaP 3) (r := 1 / 200)
      (A := (21204825 / 10000000 : ℝ)) (w := (21204825 / 10000000 : ℝ) - 1 / 200) (s := (21204825 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d3Eu 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (21204825 / 10000000 : ℝ)) (k := 2) (s := (21204825 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1055867 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d3Hi, d3Eu, d3El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 2) (p := pentaP 3) (r := 1 / 200)
      (A := (33799077 / 10000000 : ℝ)) (w := (33799077 / 10000000 : ℝ) - 1 / 200) (s := (33799077 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d3Eu 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (33799077 / 10000000 : ℝ)) (k := 5) (s := (33799077 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33065 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d3Hi, d3Eu, d3El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 3) (p := pentaP 3) (r := 1 / 200)
      (A := (21269724 / 10000000 : ℝ)) (w := (21269724 / 10000000 : ℝ) - 1 / 200) (s := (21269724 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d3Eu 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (21269724 / 10000000 : ℝ)) (k := 2) (s := (21269724 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1041414 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d3Hi, d3Eu, d3El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 4) (p := pentaP 3) (r := 1 / 200)
      (A := (942736 / 10000000 : ℝ)) (w := (942736 / 10000000 : ℝ) + 1 / 200) (t := (942736 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d3El 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (942736 / 10000000 : ℝ)) (k := 0) (s := (942736 / 10000000 : ℝ) ^ 2 / 2) (T := 9955661 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d3Hi, d3Eu, d3El]
      norm_num

theorem d3_hap : ∀ i, |normProj (pentaS i) (pentaP 3) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 3)) ^ 2) - d3Ap i| ≤ d3Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 3))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 3)) ^ 2))
      (L := d3El 0) (U := d3Eu 0) (ap := d3Ap 0) (ep := d3Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (903543 / 10000000 : ℝ)) (k := 0) (s := (903543 / 10000000 : ℝ) ^ 2 / 2) (T := 9959263 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 3) (A := (903543 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 3) (A := (903542 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (903542 / 10000000 : ℝ)) (k := 0) (s := (903542 / 10000000 : ℝ) ^ 2 / 2) (T := 9959264 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d3Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d3Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d3El, d3Eu, d3Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 3))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 3)) ^ 2))
      (L := d3El 1) (U := d3Eu 1) (ap := d3Ap 1) (ep := d3Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (21204826 / 10000000 : ℝ)) (k := 2) (s := (21204826 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1055866 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 3) (A := (21204826 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 3) (A := (21204825 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (21204825 / 10000000 : ℝ)) (k := 2) (s := (21204825 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1055867 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d3Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d3Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d3El, d3Eu, d3Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 3))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 3)) ^ 2))
      (L := d3El 2) (U := d3Eu 2) (ap := d3Ap 2) (ep := d3Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (33799078 / 10000000 : ℝ)) (k := 5) (s := (33799078 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33064 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 3) (A := (33799078 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 3) (A := (33799077 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (33799077 / 10000000 : ℝ)) (k := 5) (s := (33799077 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33065 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d3Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d3Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d3El, d3Eu, d3Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 3))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 3)) ^ 2))
      (L := d3El 3) (U := d3Eu 3) (ap := d3Ap 3) (ep := d3Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (21269725 / 10000000 : ℝ)) (k := 2) (s := (21269725 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1041413 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 3) (A := (21269725 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 3) (A := (21269724 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (21269724 / 10000000 : ℝ)) (k := 2) (s := (21269724 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1041414 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d3Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d3Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d3El, d3Eu, d3Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 3))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 3)) ^ 2))
      (L := d3El 4) (U := d3Eu 4) (ap := d3Ap 4) (ep := d3Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (942736 / 10000000 : ℝ)) (k := 0) (s := (942736 / 10000000 : ℝ) ^ 2 / 2) (T := 9955661 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 3) (A := (942736 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 3) (A := (942735 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (942735 / 10000000 : ℝ)) (k := 0) (s := (942735 / 10000000 : ℝ) ^ 2 / 2) (T := 9955662 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d3Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d3Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d3El, d3Eu, d3Ep]
      norm_num

theorem d3 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 3) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 3) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 3)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 3) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d3Hi) (ap := d3Ap) (ep := d3Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d3_hhi ?_ ?_ ?_ d3_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d3Hi, d3Eu, d3El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d3Hi, d3Eu, d3El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d3Hi, d3Eu, d3El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d3Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d3Ap, d3El, d3Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d3Ep]
    norm_num
  · norm_num

end GmmModes
