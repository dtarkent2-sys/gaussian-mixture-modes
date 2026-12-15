module

public import Lemmas.GmmSlabFoundation
public import Lemmas.SlabSecondDeriv

@[expose] public section

set_option autoImplicit false

open GmmModes in
theorem slab_hasDerivAt_seg_zero {k : ℕ} (S : Fin k → Slab2D) (x y : Pt2) :
    HasDerivAt (fun u : ℝ => slabDensity S (segPt x y u))
      (-(∑ i : Fin k, normProj (S i) x * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) x) ^ 2) * dirProj (S i) x y)) 0 := by
  classical
  let u : Fin k → ℝ → ℝ := fun i t => normProj (S i) (segPt x y t)
  let du : Fin k → ℝ := fun i => dirProj (S i) x y
  let f : Fin k → ℝ → ℝ := fun i t => Real.exp (-(1 / 2 : ℝ) * (u i t) ^ 2)
  let f' : Fin k → ℝ → ℝ := fun i t => -(u i t * du i) * f i t
  have hu : ∀ (i : Fin k) (t : ℝ), HasDerivAt (fun s => u i s) (du i) t := by
    intro i t
    have hcongr : (fun s => u i s) =
        (fun s : ℝ => normProj (S i) x + s * dirProj (S i) x y) := by
      funext s
      exact normProj_segPt (S i) x y s
    rw [hcongr]
    have h2 : HasDerivAt (fun s : ℝ => normProj (S i) x + s * dirProj (S i) x y)
        (dirProj (S i) x y) t := by
      have h3 := ((hasDerivAt_id t).mul_const (dirProj (S i) x y)).const_add (normProj (S i) x)
      simpa using h3
    simpa [du] using h2
  have hf : ∀ (i : Fin k) (t : ℝ), HasDerivAt (fun s => f i s) (f' i t) t := by
    intro i t
    have h2 := (((hu i t).pow 2).const_mul (-(1 / 2 : ℝ))).exp
    convert h2 using 1
    all_goals first
      | (funext s; rfl)
      | (simp only [f, f']; norm_num; ring_nf)
  have hsum : ∀ (s : Finset (Fin k)) (t : ℝ),
      HasDerivAt (fun u : ℝ => ∑ i ∈ s, f i u) (∑ i ∈ s, f' i t) t := by
    intro s t
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const t (0 : ℝ)
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a t).add ih
  have hcongr : (fun u : ℝ => slabDensity S (segPt x y u)) =
      (fun s => ∑ i : Fin k, f i s) := by
    funext s
    simp [slabDensity, f, u, segPt, normProj]
  rw [hcongr]
  have hmain := hsum Finset.univ 0
  have hgoal : (∑ i : Fin k, f' i 0) =
      -(∑ i : Fin k, normProj (S i) x * Real.exp (-(1 / 2 : ℝ) * (normProj (S i) x) ^ 2) * dirProj (S i) x y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hu0 : u i 0 = normProj (S i) x := by
      simp [u, normProj_segPt]
    simp only [f', f, hu0]
    ring
  rw [hgoal] at hmain
  exact hmain
