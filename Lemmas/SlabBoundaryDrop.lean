module

public import Lemmas.GmmSlabFoundation
public import Lemmas.SlabSecondDeriv
public import Lemmas.SlabFirstDeriv
public import Lemmas.SlabConcavity
public import Lemmas.TaylorTangent

@[expose] public section

set_option autoImplicit false

open GmmModes

namespace GmmModes

lemma dirProj_segPt_right (s : Slab2D) (p y : Pt2) (t : ℝ) :
    dirProj s (segPt p y t) y = (1 - t) * dirProj s p y := by
  unfold dirProj segPt
  ring

lemma distSq_segPt_right (p y : Pt2) (t : ℝ) :
    distSq (segPt p y t) y = (1 - t) ^ 2 * distSq p y := by
  have h := distSq_seg_eq p y y t
  have hyy : distSq y y = 0 := by
    unfold distSq
    ring
  rw [hyy] at h
  show distSq ((1 - t) * p.1 + t * y.1, (1 - t) * p.2 + t * y.2) y =
    (1 - t) ^ 2 * distSq p y
  rw [h]
  ring

end GmmModes

open GmmModes in
theorem slab_boundary_drop_of_psi_bound {k : ℕ} (S : Fin k → Slab2D) (p : Pt2)
    {r c G : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hpsi : ∀ x y : Pt2, distSq x p ≤ r ^ 2 → distSq y p ≤ r ^ 2 →
      (∑ i : Fin k, ((normProj (S i) x) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (S i) x) ^ 2) *
        (dirProj (S i) x y) ^ 2) ≤ -c * distSq x y)
    (hdir : ∀ y : Pt2, distSq y p ≤ r ^ 2 →
      |∑ i : Fin k, normProj (S i) p * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) p) ^ 2) *
        dirProj (S i) p y| ≤ G * Real.sqrt (distSq y p))
    (hkey : G * r < c / 2 * r ^ 2) :
    ∀ y : Pt2, distSq y p = r ^ 2 → slabDensity S y < slabDensity S p := by
  intro y hy
  have hbound : ∀ u ∈ Set.Ioo (0:ℝ) 1,
      (∑ i : Fin k, ((normProj (S i) (segPt p y u)) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (S i) (segPt p y u)) ^ 2) *
        (dirProj (S i) p y) ^ 2) ≤ -(c * distSq p y) := by
    intro u hu
    have hzu : distSq (segPt p y u) p ≤ r ^ 2 := by
      have hmem := seg_mem_closedDisk (x := p) (y := y) (t := u)
        (center_mem_closedDisk p r) (le_of_eq hy) (le_of_lt hu.1) (le_of_lt hu.2)
      exact hmem
    have hyu : distSq y p ≤ r ^ 2 := le_of_eq hy
    have h := hpsi (segPt p y u) y hzu hyu
    have hfac : (∑ i : Fin k, ((normProj (S i) (segPt p y u)) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (S i) (segPt p y u)) ^ 2) *
          (dirProj (S i) (segPt p y u) y) ^ 2) =
        (1 - u) ^ 2 * (∑ i : Fin k, ((normProj (S i) (segPt p y u)) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (S i) (segPt p y u)) ^ 2) *
          (dirProj (S i) p y) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [dirProj_segPt_right (S i) p y u, mul_pow]
      ring
    rw [hfac, distSq_segPt_right p y u] at h
    have hR : -c * ((1 - u) ^ 2 * distSq p y) = (1 - u) ^ 2 * (-(c * distSq p y)) := by
      ring
    rw [hR] at h
    have hpos : 0 < (1 - u) ^ 2 := by
      have hu1 : 0 < 1 - u := by linarith [hu.2]
      positivity
    exact le_of_mul_le_mul_left h hpos
  obtain ⟨ψ', ψ'', h1, h2', hval⟩ := slab_second_deriv_formula S p y
  have hK : ∀ u ∈ Set.Ioo (0:ℝ) 1, ψ'' u ≤ -(c * distSq p y) := by
    intro u hu
    rw [hval u]
    exact hbound u hu
  have hT := le_add_deriv_sub_of_deriv2_le
    (φ := fun u : ℝ => slabDensity S (segPt p y u)) (φ' := ψ') (φ'' := ψ'')
    (K := c * distSq p y) (fun t _ => h1 t) (fun t _ => h2' t) hK
  rw [segPt_one, segPt_zero] at hT
  have hd0 := slab_hasDerivAt_seg_zero S p y
  have hpsi0 : ψ' 0 = -(∑ i : Fin k, normProj (S i) p *
      Real.exp (-(1 / 2 : ℝ) * (normProj (S i) p) ^ 2) * dirProj (S i) p y) :=
    (hd0.unique (h1 0)).symm
  have hdir0 := hdir y (le_of_eq hy)
  have hsq : Real.sqrt (distSq y p) = r := by
    rw [hy, Real.sqrt_sq hr.le]
  rw [hsq] at hdir0
  have hle : ψ' 0 ≤ G * r := by
    rw [hpsi0]
    have habs := abs_le.mp hdir0
    linarith [habs.1]
  have harith : (c * distSq p y) / 2 = c / 2 * r ^ 2 := by
    rw [distSq_comm, hy]
    ring
  rw [harith] at hT
  linarith
