module

public import Lemmas.GmmSlabFoundation
public import Lemmas.SlabConcavity
public import Lemmas.SlabSecondDeriv

@[expose] public section

set_option autoImplicit false

open Filter Topology

theorem double_triangle_fan_persistence {k N : ℕ}
    (S : ℝ → Fin k → GmmModes.Slab2D)
    (hcontA : ∀ i, Continuous (fun ε => (S ε i).angle))
    (hcontO : ∀ i, Continuous (fun ε => (S ε i).offset))
    (p : Fin N → GmmModes.Pt2) (r c : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hc : ∀ j, 0 < c j)
    (hhess0 : ∀ j, ∀ x ∈ GmmModes.closedDisk (p j) (r j), ∀ h : GmmModes.Pt2,
      (∑ i : Fin k, ((GmmModes.normProj (S 0 i) x) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (GmmModes.normProj (S 0 i) x) ^ 2) *
        (Real.cos (S 0 i).angle * h.1 + Real.sin (S 0 i).angle * h.2) ^ 2) ≤
      -(c j) * (h.1 ^ 2 + h.2 ^ 2))
    (hbdy0 : ∀ j, ∀ y : GmmModes.Pt2, GmmModes.distSq y (p j) = (r j) ^ 2 →
      GmmModes.slabDensity (S 0) y < GmmModes.slabDensity (S 0) (p j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
      (∀ j, GmmModes.IsStronglyConcaveOn (GmmModes.slabDensity (S ε))
        (GmmModes.closedDisk (p j) (r j)) (c j / 2)) ∧
      (∀ j, ∀ y : GmmModes.Pt2, GmmModes.distSq y (p j) = (r j) ^ 2 →
        GmmModes.slabDensity (S ε) y < GmmModes.slabDensity (S ε) (p j)) := by
  have hcont_slab : Continuous (fun q : ℝ × GmmModes.Pt2 => GmmModes.slabDensity (S q.1) q.2) := by
    unfold GmmModes.slabDensity
    refine continuous_finsetSum _ fun i _ => ?_
    have hA : Continuous (fun q : ℝ × GmmModes.Pt2 => (S q.1 i).angle) :=
      (hcontA i).comp continuous_fst
    have hO : Continuous (fun q : ℝ × GmmModes.Pt2 => (S q.1 i).offset) :=
      (hcontO i).comp continuous_fst
    fun_prop
  let H : ℝ → GmmModes.Pt2 → GmmModes.Pt2 → ℝ := fun ε x h =>
    ∑ i : Fin k, ((GmmModes.normProj (S ε i) x) ^ 2 - 1) *
      Real.exp (-(1 / 2 : ℝ) * (GmmModes.normProj (S ε i) x) ^ 2) *
      (Real.cos (S ε i).angle * h.1 + Real.sin (S ε i).angle * h.2) ^ 2
  have hcont_H : Continuous (fun q : ℝ × (GmmModes.Pt2 × GmmModes.Pt2) => H q.1 q.2.1 q.2.2) := by
    dsimp only [H]
    refine continuous_finsetSum _ fun i _ => ?_
    unfold GmmModes.normProj
    have hA : Continuous (fun q : ℝ × (GmmModes.Pt2 × GmmModes.Pt2) => (S q.1 i).angle) :=
      (hcontA i).comp continuous_fst
    have hO : Continuous (fun q : ℝ × (GmmModes.Pt2 × GmmModes.Pt2) => (S q.1 i).offset) :=
      (hcontO i).comp continuous_fst
    fun_prop
  have hbdy_ev : ∀ j : Fin N, ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ y : GmmModes.Pt2, GmmModes.distSq y (p j) = (r j) ^ 2 →
        GmmModes.slabDensity (S ε) y < GmmModes.slabDensity (S ε) (p j) := by
    intro j
    have hcmp : IsCompact {y : GmmModes.Pt2 | GmmModes.distSq y (p j) = (r j) ^ 2} :=
      GmmModes.isCompact_circle (p j) (r j) (hr j).le
    have hcont_rhs : Continuous (fun q : ℝ × GmmModes.Pt2 => GmmModes.slabDensity (S q.1) (p j)) := by
      unfold GmmModes.slabDensity
      refine continuous_finsetSum _ fun i _ => ?_
      have hA : Continuous (fun q : ℝ × GmmModes.Pt2 => (S q.1 i).angle) :=
        (hcontA i).comp continuous_fst
      have hO : Continuous (fun q : ℝ × GmmModes.Pt2 => (S q.1 i).offset) :=
        (hcontO i).comp continuous_fst
      fun_prop
    have hpt : ∀ y ∈ {y : GmmModes.Pt2 | GmmModes.distSq y (p j) = (r j) ^ 2},
        ∀ᶠ q in 𝓝 ((0 : ℝ), y),
          GmmModes.slabDensity (S q.1) q.2 < GmmModes.slabDensity (S q.1) (p j) := by
      intro y hy
      exact hcont_slab.continuousAt.eventually_lt hcont_rhs.continuousAt (hbdy0 j y hy)
    exact hcmp.eventually_forall_of_forall_eventually hpt
  have hconc_ev : ∀ j : Fin N, ∀ᶠ ε in 𝓝 (0 : ℝ),
      GmmModes.IsStronglyConcaveOn (GmmModes.slabDensity (S ε))
        (GmmModes.closedDisk (p j) (r j)) (c j / 2) := by
    intro j
    let U : Set GmmModes.Pt2 := {h : GmmModes.Pt2 | GmmModes.distSq h (0, 0) = (1 : ℝ) ^ 2}
    have hcmp : IsCompact (GmmModes.closedDisk (p j) (r j) ×ˢ U) :=
      (GmmModes.isCompact_closedDisk (p j) (r j) (hr j).le).prod
        (GmmModes.isCompact_circle (0, 0) 1 (by norm_num))
    have hpt : ∀ xh ∈ GmmModes.closedDisk (p j) (r j) ×ˢ U,
        ∀ᶠ q in 𝓝 ((0 : ℝ), xh), H q.1 q.2.1 q.2.2 < -(c j / 2) := by
      intro xh hxh
      have hunit : xh.2.1 ^ 2 + xh.2.2 ^ 2 = 1 := by
        have hu : GmmModes.distSq xh.2 (0, 0) = (1 : ℝ) ^ 2 := hxh.2
        unfold GmmModes.distSq at hu
        linarith
      have h0 : H 0 xh.1 xh.2 < -(c j / 2) := by
        have hle := hhess0 j xh.1 hxh.1 xh.2
        have hcj := hc j
        dsimp only [H]
        rw [hunit] at hle
        linarith
      exact hcont_H.continuousAt.eventually_lt continuousAt_const h0
    have hH_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ xh ∈ GmmModes.closedDisk (p j) (r j) ×ˢ U,
        H ε xh.1 xh.2 < -(c j / 2) :=
      hcmp.eventually_forall_of_forall_eventually (P := fun ε xh => H ε xh.1 xh.2 < -(c j / 2)) hpt
    filter_upwards [hH_ev] with ε hε
    refine slab_strongly_concave_of_seg_deriv2_bound (S ε) (p j) (half_pos (hc j)) ?_
    intro x y hx hy t ht
    have hz : GmmModes.segPt x y t ∈ GmmModes.closedDisk (p j) (r j) :=
      GmmModes.seg_mem_closedDisk hx hy ht.1.le ht.2.le
    by_cases hd0 : GmmModes.distSq x y = 0
    · have hxy : x = y := (GmmModes.distSq_eq_zero x y).mp hd0
      subst hxy
      have hdir0 : ∀ i : Fin k, GmmModes.dirProj (S ε i) x x = 0 := by
        intro i
        unfold GmmModes.dirProj
        ring
      simp [hd0, hdir0]
    · have hdpos : 0 < GmmModes.distSq x y :=
        lt_of_le_of_ne (GmmModes.distSq_nonneg x y) (Ne.symm hd0)
      set s : ℝ := Real.sqrt (GmmModes.distSq x y)
      have hspos : 0 < s := Real.sqrt_pos.mpr hdpos
      have hssq : s ^ 2 = GmmModes.distSq x y := Real.sq_sqrt hdpos.le
      let u : GmmModes.Pt2 := ((y.1 - x.1) / s, (y.2 - x.2) / s)
      have huU : u ∈ U := by
        show GmmModes.distSq u (0, 0) = (1 : ℝ) ^ 2
        unfold GmmModes.distSq
        dsimp only [u]
        have hsne : s ≠ 0 := hspos.ne'
        have hd_eq : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 = s ^ 2 := by
          rw [hssq]
          unfold GmmModes.distSq
          ring
        field_simp [hsne]
        linarith
      have hHu : H ε (GmmModes.segPt x y t) u < -(c j / 2) := hε (GmmModes.segPt x y t, u) ⟨hz, huU⟩
      have hscale :
          (∑ i : Fin k, ((GmmModes.normProj (S ε i) (GmmModes.segPt x y t)) ^ 2 - 1) *
            Real.exp (-(1 / 2 : ℝ) * (GmmModes.normProj (S ε i) (GmmModes.segPt x y t)) ^ 2) *
            (GmmModes.dirProj (S ε i) x y) ^ 2) =
          GmmModes.distSq x y * H ε (GmmModes.segPt x y t) u := by
        dsimp only [H]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdir_eq : (GmmModes.dirProj (S ε i) x y) ^ 2 =
            GmmModes.distSq x y *
              (Real.cos (S ε i).angle * u.1 + Real.sin (S ε i).angle * u.2) ^ 2 := by
          unfold GmmModes.dirProj
          dsimp only [u]
          have hsne : s ≠ 0 := hspos.ne'
          rw [← hssq]
          field_simp [hsne]
        rw [hdir_eq]
        ring
      rw [hscale]
      nlinarith
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ j, GmmModes.IsStronglyConcaveOn (GmmModes.slabDensity (S ε))
        (GmmModes.closedDisk (p j) (r j)) (c j / 2)) ∧
      (∀ j, ∀ y : GmmModes.Pt2, GmmModes.distSq y (p j) = (r j) ^ 2 →
        GmmModes.slabDensity (S ε) y < GmmModes.slabDensity (S ε) (p j)) :=
    (Filter.eventually_all.mpr hconc_ev).and (Filter.eventually_all.mpr hbdy_ev)
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hprop⟩ := hall
  refine ⟨δ, hδ, fun ε hε => hprop ?_⟩
  simpa [Real.dist_eq] using hε
