module

public import Lemmas.SlabCertEngine

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open GmmModes

namespace GmmModes

theorem slab_disk_cert {k : ℕ} (S : Fin k → Slab2D) (p : Pt2) {r c G : ℝ}
    (hr : 0 < r) (hGpos : 0 < G)
    (α β hi ap ep : Fin k → ℝ)
    (hα : ∀ i, Real.cos (S i).angle = α i)
    (hβ : ∀ i, Real.sin (S i).angle = β i)
    (hhi : ∀ i x, distSq x p ≤ r ^ 2 →
      (normProj (S i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) x) ^ 2) ≤ hi i)
    (hA : (∑ i, hi i * α i ^ 2) + c < 0)
    (hB : (∑ i, hi i * β i ^ 2) + c < 0)
    (hC : 0 ≤ ((∑ i, hi i * α i ^ 2) + c) * ((∑ i, hi i * β i ^ 2) + c)
            - (∑ i, hi i * (α i * β i)) ^ 2)
    (hap : ∀ i, |normProj (S i) p * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) p) ^ 2) - ap i| ≤ ep i)
    (hep0 : ∀ i, 0 ≤ ep i)
    (hX : 4 * ((∑ i, ap i * α i) ^ 2 + (∑ i, ap i * β i) ^ 2) ≤ G ^ 2)
    (hXe : 8 * (∑ i, ep i) ^ 2 ≤ G ^ 2)
    (hkey : G * r < c / 2 * r ^ 2) :
    IsStronglyConcaveOn (slabDensity S) (closedDisk p r) c ∧
      (∀ y : Pt2, distSq y p = r ^ 2 → slabDensity S y < slabDensity S p) := by
  have hc : 0 < c := by nlinarith [hr, hkey, hGpos]
  have hpair : ∀ x y : Pt2, distSq x p ≤ r ^ 2 → distSq y p ≤ r ^ 2 →
      ∑ i, (normProj (S i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) x) ^ 2) *
        (dirProj (S i) x y) ^ 2 ≤ -c * distSq x y := by
    intro x y hx hy
    have hγ : ∀ i, dirProj (S i) x y = α i * (y.1 - x.1) + β i * (y.2 - x.2) := by
      intro i
      simp only [dirProj, hα i, hβ i]
    have h1 : ∑ i, (normProj (S i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) x) ^ 2) *
        (dirProj (S i) x y) ^ 2 ≤ ∑ i, hi i * (dirProj (S i) x y) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hhi i x hx) (sq_nonneg _)
    have h2 : ∑ i, hi i * (dirProj (S i) x y) ^ 2 =
        (∑ i, hi i * α i ^ 2) * (y.1 - x.1) ^ 2
          + 2 * (∑ i, hi i * (α i * β i)) * (y.1 - x.1) * (y.2 - x.2)
          + (∑ i, hi i * β i ^ 2) * (y.2 - x.2) ^ 2 := by
      simp only [hγ]
      rw [sum_sq_form hi α β (y.1 - x.1) (y.2 - x.2)]
      ring
    have h3 := quad_le_neg_of_disc (a11 := ∑ i, hi i * α i ^ 2)
      (a12 := ∑ i, hi i * (α i * β i)) (a22 := ∑ i, hi i * β i ^ 2) (c := c) hA hC
      (y.1 - x.1) (y.2 - x.2)
    have h4 : distSq x y = (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 := by
      simp only [distSq]; ring
    calc ∑ i, (normProj (S i) x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) x) ^ 2) *
          (dirProj (S i) x y) ^ 2
        ≤ ∑ i, hi i * (dirProj (S i) x y) ^ 2 := h1
      _ = (∑ i, hi i * α i ^ 2) * (y.1 - x.1) ^ 2
            + 2 * (∑ i, hi i * (α i * β i)) * (y.1 - x.1) * (y.2 - x.2)
            + (∑ i, hi i * β i ^ 2) * (y.2 - x.2) ^ 2 := h2
      _ ≤ -c * ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) := h3
      _ = -c * distSq x y := by rw [h4]
  have hdir : ∀ y : Pt2, distSq y p ≤ r ^ 2 →
      |∑ i, normProj (S i) p * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) p) ^ 2) *
        dirProj (S i) p y| ≤ G * Real.sqrt (distSq y p) := by
    intro y hy
    have hdist : distSq y p = (y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2 := rfl
    have hγ : ∀ i, dirProj (S i) p y = α i * (y.1 - p.1) + β i * (y.2 - p.2) := by
      intro i
      simp only [dirProj, hα i, hβ i]
    have hsplit : ∑ i, normProj (S i) p * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) p) ^ 2) *
          dirProj (S i) p y
        = ((∑ i, ap i * α i) * (y.1 - p.1) + (∑ i, ap i * β i) * (y.2 - p.2))
          + ∑ i, (normProj (S i) p * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) p) ^ 2) - ap i)
              * dirProj (S i) p y := by
      have hlin : (∑ i, ap i * α i) * (y.1 - p.1) + (∑ i, ap i * β i) * (y.2 - p.2)
          = ∑ i, ap i * (α i * (y.1 - p.1) + β i * (y.2 - p.2)) :=
        (sum_lin_form ap α β (y.1 - p.1) (y.2 - p.2)).symm
      rw [hlin, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hγ i]
      try ring
    have hB1 : |(∑ i, ap i * α i) * (y.1 - p.1) + (∑ i, ap i * β i) * (y.2 - p.2)|
        ≤ (G / 2) * Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) := by
      have h1 := lin_form_abs_le (X := ∑ i, ap i * α i) (Y := ∑ i, ap i * β i)
        (V1 := y.1 - p.1) (V2 := y.2 - p.2)
      have h2 : Real.sqrt ((∑ i, ap i * α i) ^ 2 + (∑ i, ap i * β i) ^ 2) ≤ G / 2 :=
        sqrt_le_half_of_four hGpos hX
      have h3 : 0 ≤ Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) := Real.sqrt_nonneg _
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 h3)
    have hB2 : |∑ i, (normProj (S i) p * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) p) ^ 2) - ap i)
          * dirProj (S i) p y|
        ≤ (G / 2) * Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) := by
      have hstep1 : |∑ i, (normProj (S i) p * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) p) ^ 2) - ap i)
            * dirProj (S i) p y|
          ≤ ∑ i, ep i * (|y.1 - p.1| + |y.2 - p.2|) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
        intro i _
        refine le_trans (le_of_eq (abs_mul _ _)) (mul_le_mul (hap i) ?_ (abs_nonneg _) (hep0 i))
        exact psi_abs_cos_sin (S i) p y (hα i) (hβ i)
      have hstep2 : ∑ i, ep i * (|y.1 - p.1| + |y.2 - p.2|)
          = (∑ i, ep i) * (|y.1 - p.1| + |y.2 - p.2|) := by
        rw [Finset.sum_mul]
      have hep : 0 ≤ ∑ i, ep i := Finset.sum_nonneg (fun i _ => hep0 i)
      have hstep3 : (∑ i, ep i) * (|y.1 - p.1| + |y.2 - p.2|)
          ≤ (G / 2) * Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) := by
        have h1 : (∑ i, ep i) * Real.sqrt 2 ≤ G / 2 :=
          mul_sqrt_two_le_half hep hGpos hXe
        have h2 : |y.1 - p.1| + |y.2 - p.2| ≤
            Real.sqrt 2 * Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) := abs_add_two_le
        have h3 : 0 ≤ Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) := Real.sqrt_nonneg _
        calc (∑ i, ep i) * (|y.1 - p.1| + |y.2 - p.2|)
            ≤ (∑ i, ep i) * (Real.sqrt 2 * Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2)) :=
              mul_le_mul (le_refl _) h2 (by positivity) hep
          _ = ((∑ i, ep i) * Real.sqrt 2) * Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) := by ring
          _ ≤ (G / 2) * Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) :=
              mul_le_mul_of_nonneg_right h1 h3
      exact le_trans (le_trans hstep1 (le_of_eq hstep2)) hstep3
    rw [hsplit, hdist]
    have hsum := abs_add_le_abs_add_abs
      ((∑ i, ap i * α i) * (y.1 - p.1) + (∑ i, ap i * β i) * (y.2 - p.2))
      (∑ i, (normProj (S i) p * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) p) ^ 2) - ap i)
        * dirProj (S i) p y)
    have hG2 : ((G / 2) * Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2))
        + ((G / 2) * Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2))
        = G * Real.sqrt ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) := by ring
    linarith
  constructor
  · refine slab_strongly_concave_of_seg_deriv2_bound S p hc ?_
    intro x y hx hy t ht
    have hmem : segPt x y t ∈ closedDisk p r := seg_mem_closedDisk hx hy ht.1.le ht.2.le
    have h := hpair (segPt x y t) y hmem hy
    have hseg2 : ∀ i, dirProj (S i) (segPt x y t) y = (1 - t) * dirProj (S i) x y := by
      intro i
      simp only [dirProj, segPt]
      ring
    have hs2 : distSq (segPt x y t) y = (1 - t) ^ 2 * distSq x y := by
      simp only [distSq, segPt]
      ring
    rw [Finset.sum_congr rfl (fun i _ => by rw [hseg2 i, mul_pow]), hs2] at h
    have hfac : ∑ i, (normProj (S i) (segPt x y t) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (S i) (segPt x y t)) ^ 2) *
            ((1 - t) ^ 2 * (dirProj (S i) x y) ^ 2)
        = (1 - t) ^ 2 * ∑ i, (normProj (S i) (segPt x y t) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (S i) (segPt x y t)) ^ 2) *
            (dirProj (S i) x y) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfac] at h
    have hpos : (0:ℝ) < (1 - t) ^ 2 := by
      have h1t : 0 < 1 - t := by linarith [ht.2]
      positivity
    have hgoal : -c * ((1 - t) ^ 2 * distSq x y) = (1 - t) ^ 2 * (-c * distSq x y) := by ring
    rw [hgoal] at h
    by_contra hcon
    push Not at hcon
    have hlt : (1 - t) ^ 2 * (-c * distSq x y) < (1 - t) ^ 2 *
        ∑ i, (normProj (S i) (segPt x y t) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (S i) (segPt x y t)) ^ 2) *
            (dirProj (S i) x y) ^ 2 := mul_lt_mul_of_pos_left hcon hpos
    linarith
  · intro y hy
    exact slab_boundary_drop_of_psi_bound S p hr hc hpair hdir hkey y hy

end GmmModes
