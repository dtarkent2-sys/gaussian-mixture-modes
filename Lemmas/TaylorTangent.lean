module

public import Mathlib

@[expose] public section

theorem le_add_deriv_sub_of_deriv2_le {φ φ' φ'' : ℝ → ℝ} {K : ℝ}
    (h1 : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hle : ∀ t ∈ Set.Ioo (0:ℝ) 1, φ'' t ≤ -K) :
    φ 1 ≤ φ 0 + φ' 0 - K / 2 := by
  let g : ℝ → ℝ := fun t => -φ t + φ' 0 * t - (K / 2) * t ^ 2
  have hconv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0:ℝ) 1)
      (f' := fun t : ℝ => -φ' t + φ' 0 - K * t)
      (f'' := fun t : ℝ => -φ'' t - K) ?_ ?_ ?_ ?_
    · intro x hx
      have ha : ContinuousAt (fun t : ℝ => -φ t) x := (h1 x hx).continuousAt.neg
      have hb : ContinuousAt (fun t : ℝ => φ' 0 * t) x := by fun_prop
      have hc : ContinuousAt (fun t : ℝ => (K / 2) * t ^ 2) x := by fun_prop
      exact (ha.add hb).sub hc |>.continuousWithinAt
    · intro x hx
      have hxI : x ∈ Set.Icc (0:ℝ) 1 := interior_subset hx
      have ha : HasDerivAt (fun t : ℝ => -φ t) (-φ' x) x := (h1 x hxI).neg
      have hb : HasDerivAt (fun t : ℝ => φ' 0 * t) (φ' 0) x := by
        simpa using (hasDerivAt_id x).const_mul (φ' 0)
      have hc : HasDerivAt (fun t : ℝ => (K / 2) * t ^ 2) (K * x) x := by
        have h := (hasDerivAt_pow 2 x).const_mul (K / 2)
        convert h using 1
        push_cast
        ring
      have hd : HasDerivAt g ((-φ' x + φ' 0) - K * x) x := (ha.add hb).sub hc
      exact hd.hasDerivWithinAt
    · intro x hx
      have hxI : x ∈ Set.Icc (0:ℝ) 1 := interior_subset hx
      have ha : HasDerivAt (fun t : ℝ => -φ' t + φ' 0) (-φ'' x) x := by
        have h := (h2 x hxI).neg.add_const (φ' 0)
        simpa using h
      have hb : HasDerivAt (fun t : ℝ => K * t) K x := by
        simpa using (hasDerivAt_id x).const_mul K
      have hd : HasDerivAt (fun t : ℝ => -φ' t + φ' 0 - K * t) (-φ'' x - K) x :=
        ha.sub hb
      exact hd.hasDerivWithinAt
    · intro x hx
      have hxoo : x ∈ Set.Ioo (0:ℝ) 1 := by simpa [interior_Icc] using hx
      linarith [hle x hxoo]
  have h0 : HasDerivWithinAt g 0 (Set.Icc (0:ℝ) 1) 0 := by
    have ha : HasDerivAt (fun t : ℝ => -φ t) (-φ' 0) 0 :=
      (h1 0 (by norm_num)).neg
    have hb : HasDerivAt (fun t : ℝ => φ' 0 * t) (φ' 0) 0 := by
      simpa using (hasDerivAt_id 0).const_mul (φ' 0)
    have hc : HasDerivAt (fun t : ℝ => (K / 2) * t ^ 2) (K * 0) 0 := by
      have h := (hasDerivAt_pow 2 0).const_mul (K / 2)
      convert h using 1
      push_cast
      ring
    have hd : HasDerivAt g ((-φ' 0 + φ' 0) - K * 0) 0 := (ha.add hb).sub hc
    have hz : ((-φ' 0 + φ' 0) - K * 0) = (0:ℝ) := by ring
    rw [hz] at hd
    exact hd.hasDerivWithinAt
  have hslope : (0:ℝ) ≤ slope g 0 1 :=
    hconv.le_slope_of_hasDerivWithinAt (x := 0) (y := 1) (f' := 0)
      (by norm_num) (by norm_num) (by norm_num) h0
  have hs : g 0 ≤ g 1 := by
    have h := hslope
    rw [slope_def_field] at h
    have h' : (0:ℝ) ≤ g 1 - g 0 := by simpa using h
    linarith
  have hg0 : g 0 = -φ 0 := by
    show -φ 0 + φ' 0 * 0 - (K / 2) * 0 ^ 2 = -φ 0
    ring
  have hg1 : g 1 = -φ 1 + φ' 0 - K / 2 := by
    show -φ 1 + φ' 0 * 1 - (K / 2) * 1 ^ 2 = -φ 1 + φ' 0 - K / 2
    ring
  linarith
