module

public import Lemmas.GmmSlabFoundation

@[expose] public section

set_option autoImplicit false

namespace GmmModes

noncomputable def dirProj (s : Slab2D) (x y : Pt2) : ℝ :=
  Real.cos s.angle * (y.1 - x.1) + Real.sin s.angle * (y.2 - x.2)

noncomputable def segPt (x y : Pt2) (t : ℝ) : Pt2 :=
  ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2)

lemma normProj_segPt (s : Slab2D) (x y : Pt2) (t : ℝ) :
    normProj s (segPt x y t) = normProj s x + t * dirProj s x y := by
  have h := normProj_seg s x y t
  unfold segPt dirProj
  exact h

end GmmModes

open GmmModes in
theorem slab_second_deriv_formula {k : ℕ} (S : Fin k → Slab2D) (x y : Pt2) :
    ∃ ψ' ψ'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun u : ℝ => slabDensity S (segPt x y u)) (ψ' t) t) ∧
      (∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t) ∧
      (∀ t : ℝ, ψ'' t = ∑ i : Fin k,
        ((normProj (S i) (segPt x y t)) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (S i) (segPt x y t)) ^ 2) *
          (dirProj (S i) x y) ^ 2) := by
  classical
  let u : Fin k → ℝ → ℝ := fun i t => normProj (S i) (segPt x y t)
  let du : Fin k → ℝ := fun i => dirProj (S i) x y
  let f : Fin k → ℝ → ℝ := fun i t => Real.exp (-(1 / 2 : ℝ) * (u i t) ^ 2)
  let f' : Fin k → ℝ → ℝ := fun i t => -(u i t * du i) * f i t
  let f'' : Fin k → ℝ → ℝ := fun i t => ((u i t) ^ 2 - 1) * f i t * (du i) ^ 2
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
  have hf' : ∀ (i : Fin k) (t : ℝ), HasDerivAt (fun s => f' i s) (f'' i t) t := by
    intro i t
    have h0 : HasDerivAt (fun s => u i s * du i) (du i * du i) t :=
      (hu i t).mul_const (du i)
    have h2 := h0.neg.mul (hf i t)
    convert h2 using 1
    all_goals first
      | (funext s; simp only [f', Pi.mul_apply, Pi.neg_apply])
      | (simp only [Pi.mul_apply, Pi.neg_apply, f, f', f'']; ring_nf)
  have hsum : ∀ (s : Finset (Fin k)) (t : ℝ),
      HasDerivAt (fun u : ℝ => ∑ i ∈ s, f i u) (∑ i ∈ s, f' i t) t := by
    intro s t
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const t (0 : ℝ)
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a t).add ih
  have hsum' : ∀ (s : Finset (Fin k)) (t : ℝ),
      HasDerivAt (fun u : ℝ => ∑ i ∈ s, f' i u) (∑ i ∈ s, f'' i t) t := by
    intro s t
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const t (0 : ℝ)
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf' a t).add ih
  refine ⟨fun t => ∑ i : Fin k, f' i t, fun t => ∑ i : Fin k, f'' i t, ?_, ?_, ?_⟩
  · intro t
    have hcongr : (fun u : ℝ => slabDensity S (segPt x y u)) =
        (fun s => ∑ i : Fin k, f i s) := by
      funext s
      simp [slabDensity, f, u, segPt, normProj]
    rw [hcongr]
    exact hsum Finset.univ t
  · intro t
    exact hsum' Finset.univ t
  · intro t
    simp only [f'', f, u, du]
