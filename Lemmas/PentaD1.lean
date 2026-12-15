module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d1Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1017143 / 10000000
  | 1 => 33108 / 10000000
  | 2 => 1080351 / 10000000
  | 3 => 9964981 / 10000000
  | _ => 9949199 / 10000000

noncomputable def d1El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1017142 / 10000000
  | 1 => 33107 / 10000000
  | 2 => 1080350 / 10000000
  | 3 => 9964979 / 10000000
  | _ => 9949198 / 10000000

noncomputable def d1Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 3 / 10000000
  | 1 => 4 / 10000000
  | 2 => 3 / 10000000
  | 3 => 1 / 10000000
  | _ => 1 / 10000000

noncomputable def d1Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 1).1 + pentaB i * (pentaP 1).2 - 25 / 16) *
    ((d1El i + d1Eu i) / 2)

noncomputable def d1Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((21380306 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d1Eu 0 * (1 / (1 - ((21380306 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 1 => (((33795200 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d1Eu 1 * (1 / (1 - ((33795200 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 2 => (((21096444 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d1Eu 2 * (1 / (1 - ((21096444 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 3 => (((837634 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d1El 3 * (1 - ((837634 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | _ => (((1009263 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d1El 4 * (1 - ((1009263 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))

theorem d1_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 1) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d1Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_far_of_lo (S := pentaS 0) (p := pentaP 1) (r := 1 / 200)
      (A := (21380306 / 10000000 : ℝ)) (w := (21380306 / 10000000 : ℝ) - 1 / 200) (s := (21380306 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d1Eu 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (21380306 / 10000000 : ℝ)) (k := 2) (s := (21380306 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1017143 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d1Hi, d1Eu, d1El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 1) (p := pentaP 1) (r := 1 / 200)
      (A := (33795200 / 10000000 : ℝ)) (w := (33795200 / 10000000 : ℝ) - 1 / 200) (s := (33795200 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d1Eu 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (33795200 / 10000000 : ℝ)) (k := 5) (s := (33795200 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33108 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d1Hi, d1Eu, d1El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 2) (p := pentaP 1) (r := 1 / 200)
      (A := (21096444 / 10000000 : ℝ)) (w := (21096444 / 10000000 : ℝ) - 1 / 200) (s := (21096444 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d1Eu 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (21096444 / 10000000 : ℝ)) (k := 2) (s := (21096444 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1080351 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d1Hi, d1Eu, d1El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 3) (p := pentaP 1) (r := 1 / 200)
      (A := (837634 / 10000000 : ℝ)) (w := (837634 / 10000000 : ℝ) + 1 / 200) (t := (837634 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d1El 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (837634 / 10000000 : ℝ)) (k := 0) (s := (837634 / 10000000 : ℝ) ^ 2 / 2) (T := 9964979 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d1Hi, d1Eu, d1El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 4) (p := pentaP 1) (r := 1 / 200)
      (A := (1009263 / 10000000 : ℝ)) (w := (1009263 / 10000000 : ℝ) + 1 / 200) (t := (1009263 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d1El 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (1009263 / 10000000 : ℝ)) (k := 0) (s := (1009263 / 10000000 : ℝ) ^ 2 / 2) (T := 9949198 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d1Hi, d1Eu, d1El]
      norm_num

theorem d1_hap : ∀ i, |normProj (pentaS i) (pentaP 1) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 1)) ^ 2) - d1Ap i| ≤ d1Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 1))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 1)) ^ 2))
      (L := d1El 0) (U := d1Eu 0) (ap := d1Ap 0) (ep := d1Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (21380307 / 10000000 : ℝ)) (k := 2) (s := (21380307 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1017142 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 1) (A := (21380307 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 1) (A := (21380306 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (21380306 / 10000000 : ℝ)) (k := 2) (s := (21380306 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1017143 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d1Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d1Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d1El, d1Eu, d1Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 1))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 1)) ^ 2))
      (L := d1El 1) (U := d1Eu 1) (ap := d1Ap 1) (ep := d1Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (33795201 / 10000000 : ℝ)) (k := 5) (s := (33795201 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33107 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 1) (A := (33795201 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 1) (A := (33795200 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (33795200 / 10000000 : ℝ)) (k := 5) (s := (33795200 / 10000000 : ℝ) ^ 2 / 2 - 5) (T := 33108 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d1Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d1Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d1El, d1Eu, d1Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 1))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 1)) ^ 2))
      (L := d1El 2) (U := d1Eu 2) (ap := d1Ap 2) (ep := d1Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (21096445 / 10000000 : ℝ)) (k := 2) (s := (21096445 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1080350 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 1) (A := (21096445 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 1) (A := (21096444 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (21096444 / 10000000 : ℝ)) (k := 2) (s := (21096444 / 10000000 : ℝ) ^ 2 / 2 - 2) (T := 1080351 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d1Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d1Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d1El, d1Eu, d1Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 1))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 1)) ^ 2))
      (L := d1El 3) (U := d1Eu 3) (ap := d1Ap 3) (ep := d1Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (837634 / 10000000 : ℝ)) (k := 0) (s := (837634 / 10000000 : ℝ) ^ 2 / 2) (T := 9964979 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 1) (A := (837634 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 1) (A := (837633 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (837633 / 10000000 : ℝ)) (k := 0) (s := (837633 / 10000000 : ℝ) ^ 2 / 2) (T := 9964981 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d1Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d1Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d1El, d1Eu, d1Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 1))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 1)) ^ 2))
      (L := d1El 4) (U := d1Eu 4) (ap := d1Ap 4) (ep := d1Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (1009263 / 10000000 : ℝ)) (k := 0) (s := (1009263 / 10000000 : ℝ) ^ 2 / 2) (T := 9949198 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 1) (A := (1009263 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 1) (A := (1009262 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (1009262 / 10000000 : ℝ)) (k := 0) (s := (1009262 / 10000000 : ℝ) ^ 2 / 2) (T := 9949199 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d1Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d1Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d1El, d1Eu, d1Ep]
      norm_num

theorem d1 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 1) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 1) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 1)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 1) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d1Hi) (ap := d1Ap) (ep := d1Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d1_hhi ?_ ?_ ?_ d1_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d1Hi, d1Eu, d1El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d1Hi, d1Eu, d1El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d1Hi, d1Eu, d1El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d1Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d1Ap, d1El, d1Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d1Ep]
    norm_num
  · norm_num

end GmmModes
