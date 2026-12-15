module

public import Lemmas.GmmSlabFoundation
public import Lemmas.SlabSecondDeriv
public import Lemmas.SlabFirstDeriv
public import Lemmas.SlabConcavity
public import Lemmas.SlabBoundaryDrop
public import Lemmas.QuadForm
public import Lemmas.ExpBounds

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open GmmModes

namespace GmmModes

lemma abs_add_le_abs_add_abs (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, neg_abs_le b, le_abs_self a, le_abs_self b]

lemma abs_cos_sin_le (a b θ : ℝ) :
    |a * Real.cos θ + b * Real.sin θ| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq θ; linarith
  have hsq : (a * Real.cos θ + b * Real.sin θ) ^ 2 ≤ (a ^ 2 + b ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    nlinarith [sq_nonneg (a * Real.sin θ - b * Real.cos θ)]
  rw [hsc, mul_one] at hsq
  calc |a * Real.cos θ + b * Real.sin θ|
      = Real.sqrt ((a * Real.cos θ + b * Real.sin θ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_le_sqrt hsq

lemma abs_normProj_sub_le (s : Slab2D) (x y : Pt2) :
    |normProj s y - normProj s x| ≤ Real.sqrt (distSq x y) := by
  have heq : normProj s y - normProj s x =
      Real.cos s.angle * (y.1 - x.1) + Real.sin s.angle * (y.2 - x.2) := by
    simp only [normProj]; ring
  have h := abs_cos_sin_le (y.1 - x.1) (y.2 - x.2) s.angle
  have hsq : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 = distSq x y := by
    simp only [distSq]; ring
  rw [hsq] at h
  rw [heq]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

lemma psi_le_near {u U : ℝ} (hab : |u| ≤ U) (hU1 : U ≤ 1) :
    (u ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤ (U ^ 2 - 1) * (1 - U ^ 2 / 2) := by
  have h := abs_le.mp hab
  have hu2 : u ^ 2 ≤ U ^ 2 := by nlinarith [h.1, h.2]
  have hb : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hc : 0 ≤ 1 - U ^ 2 / 2 := by nlinarith
  have h1 : 1 - U ^ 2 ≤ 1 - u ^ 2 := by nlinarith
  have h2 : Real.exp (-(1 / 2 : ℝ) * U ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : (1 - U ^ 2 / 2) ≤ Real.exp (-(1 / 2 : ℝ) * U ^ 2) := by
    have h4 := Real.add_one_le_exp (-(1 / 2 : ℝ) * U ^ 2); linarith
  have hstep : (1 - U ^ 2) * (1 - U ^ 2 / 2) ≤ (1 - u ^ 2) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
    mul_le_mul h1 (le_trans h3 h2) hc hb
  nlinarith [hstep]

lemma psi_le_far {u U m E : ℝ} (hm1 : 1 ≤ m) (hm : m ≤ |u|) (hU : |u| ≤ U)
    (hE : Real.exp (-(1 / 2 : ℝ) * m ^ 2) ≤ E) :
    (u ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤ (U ^ 2 - 1) * E := by
  have hm0 : 0 ≤ m := le_trans zero_le_one hm1
  have hu1 : 1 ≤ |u| := le_trans hm1 hm
  have habs := abs_le.mp hU
  have hm2 : m ^ 2 ≤ u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u, hm, hm0]
  have hU2 : u ^ 2 ≤ U ^ 2 := by nlinarith [habs.1, habs.2, sq_abs u]
  have hp1 : 0 ≤ u ^ 2 - 1 := by nlinarith [sq_abs u, hu1]
  have hp2 : u ^ 2 - 1 ≤ U ^ 2 - 1 := by linarith
  have he : Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤ E :=
    le_trans (Real.exp_le_exp.mpr (by nlinarith)) hE
  exact mul_le_mul hp2 he (Real.exp_pos _).le (by linarith)

lemma sum_lin_form {k : ℕ} (a α β : Fin k → ℝ) (V1 V2 : ℝ) :
    ∑ i, a i * (α i * V1 + β i * V2) = (∑ i, a i * α i) * V1 + (∑ i, a i * β i) * V2 := by
  have hterm : ∀ i : Fin k, a i * (α i * V1 + β i * V2) = (a i * α i) * V1 + (a i * β i) * V2 := by
    intro i; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_mul]

lemma sum_sq_form {k : ℕ} (hi α β : Fin k → ℝ) (V1 V2 : ℝ) :
    (∑ i, hi i * (α i * V1 + β i * V2) ^ 2)
      = (∑ i, hi i * α i ^ 2) * V1 ^ 2 + 2 * (∑ i, hi i * (α i * β i)) * (V1 * V2)
        + (∑ i, hi i * β i ^ 2) * V2 ^ 2 := by
  have hterm : ∀ i : Fin k, hi i * (α i * V1 + β i * V2) ^ 2
      = hi i * α i ^ 2 * V1 ^ 2 + 2 * (hi i * (α i * β i)) * (V1 * V2) + hi i * β i ^ 2 * V2 ^ 2 := by
    intro i; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

lemma abs_add_two_le {V1 V2 : ℝ} : |V1| + |V2| ≤ Real.sqrt 2 * Real.sqrt (V1 ^ 2 + V2 ^ 2) := by
  have h1 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (V1 ^ 2 + V2 ^ 2) := Real.sqrt_nonneg _
  have e1 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e2 : Real.sqrt (V1 ^ 2 + V2 ^ 2) ^ 2 = V1 ^ 2 + V2 ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : (|V1| + |V2|) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (V1 ^ 2 + V2 ^ 2)) ^ 2 := by
    rw [mul_pow, e1, e2]
    nlinarith [sq_abs V1, sq_abs V2, sq_nonneg (|V1| - |V2|)]
  nlinarith [abs_nonneg V1, abs_nonneg V2, mul_nonneg h1 h2]

lemma cos_arctan_pyth {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    Real.cos (Real.arctan (b / a)) = a / c := by
  rw [Real.cos_arctan]
  have h1 : 1 + (b / a) ^ 2 = (c / a) ^ 2 := by
    field_simp
    nlinarith [h]
  have h2 : Real.sqrt (1 + (b / a) ^ 2) = c / a := by
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
  rw [h2, one_div, inv_div]

lemma sin_arctan_pyth {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    Real.sin (Real.arctan (b / a)) = b / c := by
  rw [Real.sin_arctan]
  have h1 : 1 + (b / a) ^ 2 = (c / a) ^ 2 := by
    field_simp
    nlinarith [h]
  have h2 : Real.sqrt (1 + (b / a) ^ 2) = c / a := by
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
  rw [h2]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hc0 : c ≠ 0 := ne_of_gt hc
  field_simp

lemma exp_neg_one_le : Real.exp (-1) ≤ 3678794413 / 10000000000 := by
  have h := Real.exp_one_gt_d9
  have hab : (27182818283 : ℝ) / 10000000000 ≤ Real.exp 1 := by
    have h' : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt h
    linarith
  calc Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / ((27182818283 : ℝ) / 10000000000) := one_div_le_one_div_of_le (by norm_num) hab
    _ ≤ 3678794413 / 10000000000 := by norm_num

lemma exp_neg_one_ge : 3678794411 / 10000000000 ≤ Real.exp (-1) := by
  have h := Real.exp_one_lt_d9
  have hab : Real.exp 1 ≤ (27182818286 : ℝ) / 10000000000 := by
    have h' : Real.exp 1 ≤ (2.7182818286 : ℝ) := le_of_lt h
    linarith
  calc (3678794411 : ℝ) / 10000000000 ≤ 1 / ((27182818286 : ℝ) / 10000000000) := by norm_num
    _ ≤ 1 / Real.exp 1 := one_div_le_one_div_of_le (Real.exp_pos 1) hab
    _ = Real.exp (-1) := by rw [Real.exp_neg, one_div]

lemma exp_neg_nat_le (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ (3678794413 / 10000000000 : ℝ) ^ k := by
  have hk : Real.exp (-(k : ℝ)) = Real.exp (-1) ^ k := by
    have h := Real.exp_nat_mul (-1 : ℝ) k
    simpa using h
  rw [hk]
  exact pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le k

lemma exp_neg_nat_ge (k : ℕ) :
    (3678794411 / 10000000000 : ℝ) ^ k ≤ Real.exp (-(k : ℝ)) := by
  have hk : Real.exp (-(k : ℝ)) = Real.exp (-1) ^ k := by
    have h := Real.exp_nat_mul (-1 : ℝ) k
    simpa using h
  rw [hk]
  exact pow_le_pow_left₀ (by norm_num) exp_neg_one_ge k

lemma partial_sum_pos {s : ℝ} (hs : 0 ≤ s) :
    (0 : ℝ) < ∑ i ∈ Finset.range 10, s ^ i / (i.factorial : ℝ) :=
  Finset.sum_pos' (fun i _ => by positivity) ⟨0, by simp, by simp⟩

lemma exp_neg_le_split (k : ℕ) {s T : ℝ} (hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    (hT : (3678794413 / 10000000000 : ℝ) ^ k *
      (∑ i ∈ Finset.range 10, s ^ i / (i.factorial : ℝ))⁻¹ ≤ T) :
    Real.exp (-((k : ℝ) + s)) ≤ T := by
  have h1 : Real.exp (-((k : ℝ) + s)) = Real.exp (-(k : ℝ)) * Real.exp (-s) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (-(k : ℝ)) ≤ (3678794413 / 10000000000 : ℝ) ^ k := exp_neg_nat_le k
  have h3 : Real.exp (-s) ≤ (∑ i ∈ Finset.range 10, s ^ i / (i.factorial : ℝ))⁻¹ :=
    exp_neg_le_inv_partial_sum hs0 le_rfl (partial_sum_pos hs0)
  rw [h1]
  exact le_trans (mul_le_mul h2 h3 (Real.exp_pos (-s)).le (by positivity)) hT

lemma exp_neg_ge_split (k : ℕ) {s T : ℝ} (hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    (hT : T ≤ (3678794411 / 10000000000 : ℝ) ^ k *
      (∑ i ∈ Finset.range 10, s ^ i / (i.factorial : ℝ) +
        s ^ 10 * 11 / ((10 : ℕ).factorial * 10))⁻¹) :
    T ≤ Real.exp (-((k : ℝ) + s)) := by
  have h1 : Real.exp (-((k : ℝ) + s)) = Real.exp (-(k : ℝ)) * Real.exp (-s) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : (3678794411 / 10000000000 : ℝ) ^ k ≤ Real.exp (-(k : ℝ)) := exp_neg_nat_ge k
  have hU : Real.exp s ≤ ∑ i ∈ Finset.range 10, s ^ i / (i.factorial : ℝ) +
      s ^ 10 * 11 / ((10 : ℕ).factorial * 10) := by
    have hb := Real.exp_bound' (x := s) hs0 _hs1 (n := 10) (by norm_num)
    have h11 : ((10 : ℕ) : ℝ) + 1 = 11 := by norm_num
    rw [h11] at hb
    simpa using hb
  have hUpos : (0 : ℝ) < ∑ i ∈ Finset.range 10, s ^ i / (i.factorial : ℝ) +
      s ^ 10 * 11 / ((10 : ℕ).factorial * 10) := by
    have h := partial_sum_pos hs0
    have h2 : (0:ℝ) ≤ s ^ 10 * 11 / ((10 : ℕ).factorial * 10) := by positivity
    linarith
  have h3 : (∑ i ∈ Finset.range 10, s ^ i / (i.factorial : ℝ) +
      s ^ 10 * 11 / ((10 : ℕ).factorial * 10))⁻¹ ≤ Real.exp (-s) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos s) hU
  rw [h1]
  exact le_trans hT (mul_le_mul h2 h3 (inv_nonneg.mpr hUpos.le) (Real.exp_pos (-(k:ℝ))).le)

lemma sqrt_two_sq (a : ℝ) : (a * Real.sqrt 2) ^ 2 = 2 * a ^ 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, h]
  ring

lemma sqrt_le_half_of_four {X Y G : ℝ} (hG : 0 < G)
    (h : 4 * (X ^ 2 + Y ^ 2) ≤ G ^ 2) :
    Real.sqrt (X ^ 2 + Y ^ 2) ≤ G / 2 := by
  have hZ : Real.sqrt (X ^ 2 + Y ^ 2) ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have hZ0 : 0 ≤ Real.sqrt (X ^ 2 + Y ^ 2) := Real.sqrt_nonneg _
  nlinarith [hZ, hZ0, hG]

lemma mul_sqrt_two_le_half {a G : ℝ} (ha : 0 ≤ a) (hG : 0 < G) (h : 8 * a ^ 2 ≤ G ^ 2) :
    a * Real.sqrt 2 ≤ G / 2 := by
  have h2 := sqrt_two_sq a
  have ha0 : 0 ≤ a * Real.sqrt 2 := mul_nonneg ha (Real.sqrt_nonneg 2)
  nlinarith [h2, ha0, hG]

lemma lin_form_abs_le {X Y V1 V2 : ℝ} :
    |X * V1 + Y * V2| ≤ Real.sqrt (X ^ 2 + Y ^ 2) * Real.sqrt (V1 ^ 2 + V2 ^ 2) := by
  have hsq : (X * V1 + Y * V2) ^ 2 ≤ (X ^ 2 + Y ^ 2) * (V1 ^ 2 + V2 ^ 2) := by
    nlinarith [sq_nonneg (X * V2 - Y * V1)]
  calc |X * V1 + Y * V2| = Real.sqrt ((X * V1 + Y * V2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((X ^ 2 + Y ^ 2) * (V1 ^ 2 + V2 ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (X ^ 2 + Y ^ 2) * Real.sqrt (V1 ^ 2 + V2 ^ 2) := Real.sqrt_mul (by positivity) _

lemma psi_abs_cos_sin (s : Slab2D) (x y : Pt2) {α β : ℝ}
    (hα : Real.cos s.angle = α) (hβ : Real.sin s.angle = β) :
    |dirProj s x y| ≤ |y.1 - x.1| + |y.2 - x.2| := by
  have h1 : |α| ≤ 1 := by rw [← hα]; exact Real.abs_cos_le_one _
  have h2 : |β| ≤ 1 := by rw [← hβ]; exact Real.abs_sin_le_one _
  have hγ : dirProj s x y = α * (y.1 - x.1) + β * (y.2 - x.2) := by
    simp only [dirProj, hα, hβ]
  rw [hγ]
  calc |α * (y.1 - x.1) + β * (y.2 - x.2)|
      ≤ |α * (y.1 - x.1)| + |β * (y.2 - x.2)| := abs_add_le_abs_add_abs _ _
    _ = |α| * |y.1 - x.1| + |β| * |y.2 - x.2| := by rw [abs_mul, abs_mul]
    _ ≤ |y.1 - x.1| + |y.2 - x.2| := by
        have h3 : |α| * |y.1 - x.1| ≤ 1 * |y.1 - x.1| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        have h4 : |β| * |y.2 - x.2| ≤ 1 * |y.2 - x.2| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        linarith

end GmmModes
