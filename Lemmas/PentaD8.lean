module

public import Lemmas.PentaData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

noncomputable def d8Eu : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 9381466 / 10000000
  | 1 => 6210786 / 10000000
  | 2 => 76828 / 10000000
  | 3 => 79137 / 10000000
  | _ => 6294518 / 10000000

noncomputable def d8El : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 9381465 / 10000000
  | 1 => 6210785 / 10000000
  | 2 => 76827 / 10000000
  | 3 => 79136 / 10000000
  | _ => 6294516 / 10000000

noncomputable def d8Ep : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => 1 / 10000000
  | 1 => 1 / 10000000
  | 2 => 4 / 10000000
  | 3 => 4 / 10000000
  | _ => 2 / 10000000

noncomputable def d8Ap : Fin 5 → ℝ := fun i =>
  (pentaA i * (pentaP 8).1 + pentaB i * (pentaP 8).2 - 25 / 16) *
    ((d8El i + d8Eu i) / 2)

noncomputable def d8Hi : Fin 5 → ℝ := fun i =>
  match i.val with
  | 0 => (((3573489 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d8El 0 * (1 - ((3573489 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 1 => (((9760100 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d8El 1 * (1 - ((9760100 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))
  | 2 => (((31205061 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d8Eu 2 * (1 / (1 - ((31205061 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | 3 => (((31110028 / 10000000 : ℝ) - 1 / 200) ^ 2 - 1) * (d8Eu 3 * (1 / (1 - ((31110028 / 10000000 : ℝ) * (1 / 200) - 1 / 80000))))
  | _ => (((9621915 / 10000000 : ℝ) + 1 / 200) ^ 2 - 1) * (d8El 4 * (1 - ((9621915 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)))

theorem d8_hhi : ∀ (i : Fin 5) (x : Pt2), distSq x (pentaP 8) ≤ (1 / 200) ^ 2 →
    (normProj (pentaS i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) x) ^ 2) ≤ d8Hi i := by
  intro i x hx
  fin_cases i
  · refine psi_near_of_hi (S := pentaS 0) (p := pentaP 8) (r := 1 / 200)
      (A := (3573489 / 10000000 : ℝ)) (w := (3573489 / 10000000 : ℝ) + 1 / 200) (t := (3573489 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d8El 0) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (3573489 / 10000000 : ℝ)) (k := 0) (s := (3573489 / 10000000 : ℝ) ^ 2 / 2) (T := 9381465 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d8Hi, d8Eu, d8El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 1) (p := pentaP 8) (r := 1 / 200)
      (A := (9760100 / 10000000 : ℝ)) (w := (9760100 / 10000000 : ℝ) + 1 / 200) (t := (9760100 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d8El 1) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (9760100 / 10000000 : ℝ)) (k := 0) (s := (9760100 / 10000000 : ℝ) ^ 2 / 2) (T := 6210785 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d8Hi, d8Eu, d8El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 2) (p := pentaP 8) (r := 1 / 200)
      (A := (31205061 / 10000000 : ℝ)) (w := (31205061 / 10000000 : ℝ) - 1 / 200) (s := (31205061 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d8Eu 2) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (31205061 / 10000000 : ℝ)) (k := 4) (s := (31205061 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 76828 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d8Hi, d8Eu, d8El]
      norm_num
  · refine psi_far_of_lo (S := pentaS 3) (p := pentaP 8) (r := 1 / 200)
      (A := (31110028 / 10000000 : ℝ)) (w := (31110028 / 10000000 : ℝ) - 1 / 200) (s := (31110028 / 10000000 : ℝ) * (1 / 200) - 1 / 80000)
      (Eu := d8Eu 3) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_upper (A := (31110028 / 10000000 : ℝ)) (k := 4) (s := (31110028 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 79137 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d8Hi, d8Eu, d8El]
      norm_num
  · refine psi_near_of_hi (S := pentaS 4) (p := pentaP 8) (r := 1 / 200)
      (A := (9621915 / 10000000 : ℝ)) (w := (9621915 / 10000000 : ℝ) + 1 / 200) (t := (9621915 / 10000000 : ℝ) * (1 / 200) + 1 / 80000)
      (El := d8El 4) rfl hx (by norm_num) ?_ (by norm_num) (by norm_num)
      (exp_neg_lower (A := (9621915 / 10000000 : ℝ)) (k := 0) (s := (9621915 / 10000000 : ℝ) ^ 2 / 2) (T := 6294516 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ?_
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · simp only [d8Hi, d8Eu, d8El]
      norm_num

theorem d8_hap : ∀ i, |normProj (pentaS i) (pentaP 8) *
    Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS i) (pentaP 8)) ^ 2) - d8Ap i| ≤ d8Ep i := by
  intro i
  fin_cases i
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 0) (pentaP 8))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 0) (pentaP 8)) ^ 2))
      (L := d8El 0) (U := d8Eu 0) (ap := d8Ap 0) (ep := d8Ep 0) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (3573489 / 10000000 : ℝ)) (k := 0) (s := (3573489 / 10000000 : ℝ) ^ 2 / 2) (T := 9381465 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 0) (p := pentaP 8) (A := (3573489 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 0) (p := pentaP 8) (A := (3573488 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (3573488 / 10000000 : ℝ)) (k := 0) (s := (3573488 / 10000000 : ℝ) ^ 2 / 2) (T := 9381466 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d8Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d8Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d8El, d8Eu, d8Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 1) (pentaP 8))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 1) (pentaP 8)) ^ 2))
      (L := d8El 1) (U := d8Eu 1) (ap := d8Ap 1) (ep := d8Ep 1) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (9760100 / 10000000 : ℝ)) (k := 0) (s := (9760100 / 10000000 : ℝ) ^ 2 / 2) (T := 6210785 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 1) (p := pentaP 8) (A := (9760100 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 1) (p := pentaP 8) (A := (9760099 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (9760099 / 10000000 : ℝ)) (k := 0) (s := (9760099 / 10000000 : ℝ) ^ 2 / 2) (T := 6210786 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d8Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d8Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d8El, d8Eu, d8Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 2) (pentaP 8))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 2) (pentaP 8)) ^ 2))
      (L := d8El 2) (U := d8Eu 2) (ap := d8Ap 2) (ep := d8Ep 2) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (31205062 / 10000000 : ℝ)) (k := 4) (s := (31205062 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 76827 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 2) (p := pentaP 8) (A := (31205062 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 2) (p := pentaP 8) (A := (31205061 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (31205061 / 10000000 : ℝ)) (k := 4) (s := (31205061 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 76828 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d8Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d8Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d8El, d8Eu, d8Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 3) (pentaP 8))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 3) (pentaP 8)) ^ 2))
      (L := d8El 3) (U := d8Eu 3) (ap := d8Ap 3) (ep := d8Ep 3) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (31110029 / 10000000 : ℝ)) (k := 4) (s := (31110029 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 79136 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 3) (p := pentaP 8) (A := (31110029 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 3) (p := pentaP 8) (A := (31110028 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (31110028 / 10000000 : ℝ)) (k := 4) (s := (31110028 / 10000000 : ℝ) ^ 2 / 2 - 4) (T := 79137 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d8Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d8Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d8El, d8Eu, d8Ep]
      norm_num
  · refine abs_mul_sub_le_of_bounds' (g := normProj (pentaS 4) (pentaP 8))
      (e := Real.exp (-(1 / 2 : ℝ) * (normProj (pentaS 4) (pentaP 8)) ^ 2))
      (L := d8El 4) (U := d8Eu 4) (ap := d8Ap 4) (ep := d8Ep 4) ?_ ?_ ?_ ?_
    · refine le_trans (exp_neg_lower (A := (9621915 / 10000000 : ℝ)) (k := 0) (s := (9621915 / 10000000 : ℝ) ^ 2 / 2) (T := 6294516 / 10000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
      refine exp_le_exp_neg_of_abs_le (S := pentaS 4) (p := pentaP 8) (A := (9621915 / 10000000 : ℝ)) ?_
      rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP]
      norm_num
    · refine le_trans (exp_le_exp_neg_of_abs_ge (S := pentaS 4) (p := pentaP 8) (A := (9621914 / 10000000 : ℝ)) (by norm_num) ?_) ?_
      · rw [normProj_penta_g]
        simp only [pentaA, pentaB, pentaP]
        norm_num
      · exact exp_neg_upper (A := (9621914 / 10000000 : ℝ)) (k := 0) (s := (9621914 / 10000000 : ℝ) ^ 2 / 2) (T := 6294518 / 10000000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [normProj_penta_g]
      simp only [d8Ap, pentaA, pentaB, pentaP, sub_self, abs_zero, d8Ep]
      norm_num
    · rw [normProj_penta_g]
      simp only [pentaA, pentaB, pentaP, d8El, d8Eu, d8Ep]
      norm_num

theorem d8 : IsStronglyConcaveOn (slabDensity pentaS) (closedDisk (pentaP 8) (1 / 200)) (1 / 250) ∧
    (∀ y : Pt2, distSq y (pentaP 8) = (1 / 200) ^ 2 → slabDensity pentaS y < slabDensity pentaS (pentaP 8)) := by
  refine slab_disk_cert (S := pentaS) (p := pentaP 8) (r := 1 / 200) (c := 1 / 250) (G := 8 / 1000000)
    (α := pentaA) (β := pentaB) (hi := d8Hi) (ap := d8Ap) (ep := d8Ep)
    (by norm_num) (by norm_num) penta_cos penta_sin d8_hhi ?_ ?_ ?_ d8_hap ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_five, d8Hi, d8Eu, d8El, pentaA]
    norm_num
  · simp only [Fin.sum_univ_five, d8Hi, d8Eu, d8El, pentaB]
    norm_num
  · simp only [Fin.sum_univ_five, d8Hi, d8Eu, d8El, pentaA, pentaB]
    norm_num
  · intro i
    fin_cases i <;> simp only [d8Ep] <;> norm_num
  · simp only [Fin.sum_univ_five, d8Ap, d8El, d8Eu, pentaA, pentaB, pentaP]
    norm_num
  · simp only [Fin.sum_univ_five, d8Ep]
    norm_num
  · norm_num

end GmmModes
