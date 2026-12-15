module

public import Lemmas.GmmSlabFoundation
public import Lemmas.SlabSecondDeriv

@[expose] public section

set_option autoImplicit false

namespace GmmModes

lemma segPt_zero (x y : Pt2) : segPt x y 0 = x := by
  unfold segPt
  ext <;> ring

lemma segPt_one (x y : Pt2) : segPt x y 1 = y := by
  unfold segPt
  ext <;> ring

lemma strongly_concave_of_deriv2_le_Ioo {K : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (h1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t)
    (hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ'' t ≤ -K) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      φ t ≥ (1 - t) * φ 0 + t * φ 1 + (K / 2) * t * (1 - t) := by
  have hsq : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (K / 2) * u ^ 2) ((K / 2) * (2 * t)) t := by
    intro t
    simpa using ((hasDerivAt_pow 2 t).const_mul (K / 2))
  have hlin : ∀ t : ℝ, HasDerivAt (fun u : ℝ => K * u) K t := by
    intro t
    simpa using ((hasDerivAt_id t).const_mul K)
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ => -φ t - (K / 2) * t ^ 2) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (f' := fun t : ℝ => -φ' t - K * t) (f'' := fun t : ℝ => -φ'' t - K) ?_ ?_ ?_ ?_
    · intro t ht
      exact ((h1 t).neg.sub (hsq t)).continuousAt.continuousWithinAt
    · intro t ht
      have hsub : HasDerivAt (fun u : ℝ => -φ u - (K / 2) * u ^ 2)
          (-φ' t - K / 2 * (2 * t)) t := (h1 t).neg.sub (hsq t)
      have heq : K / 2 * (2 * t) = K * t := by ring
      rw [heq] at hsub
      exact hsub.hasDerivWithinAt
    · intro t ht
      exact ((h2 t).neg.sub (hlin t)).hasDerivWithinAt
    · intro t ht
      have hu : t ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [interior_Icc] at ht
        exact ht
      have hb := hle t hu
      linarith
  intro t ht0 ht1
  have hcv := hconv.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, zero_add, mul_zero, sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow] at hcv
  linarith

end GmmModes

open GmmModes in
theorem slab_strongly_concave_of_seg_deriv2_bound {k : ℕ} (S : Fin k → Slab2D) (p : Pt2)
    {r c : ℝ} (hc : 0 < c)
    (hseg : ∀ x y : Pt2, distSq x p ≤ r ^ 2 → distSq y p ≤ r ^ 2 →
      ∀ t ∈ Set.Ioo (0:ℝ) 1,
        (∑ i : Fin k, ((normProj (S i) (segPt x y t)) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (S i) (segPt x y t)) ^ 2) *
          (dirProj (S i) x y) ^ 2) ≤ -c * distSq x y) :
    IsStronglyConcaveOn (slabDensity S) (closedDisk p r) c := by
  refine ⟨hc, ?_⟩
  intro x hx y hy t ht0 ht1
  obtain ⟨ψ', ψ'', h1, h2, hval⟩ := slab_second_deriv_formula S x y
  have hbound : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ψ'' u ≤ -(c * distSq x y) := by
    intro u hu
    rw [hval u]
    simpa only [neg_mul] using hseg x y hx hy u hu
  have hmain := strongly_concave_of_deriv2_le_Ioo (K := c * distSq x y)
    (φ := fun u => slabDensity S (segPt x y u)) (φ' := ψ') (φ'' := ψ'')
    h1 h2 hbound t ht0 ht1
  rw [segPt_zero, segPt_one] at hmain
  have harith : (c * distSq x y / 2) * t * (1 - t) = (c / 2) * t * (1 - t) * distSq x y := by
    ring
  rw [harith] at hmain
  simpa [segPt] using hmain
