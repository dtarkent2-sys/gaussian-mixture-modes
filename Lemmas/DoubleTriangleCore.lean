module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Set
set_option autoImplicit false

/-- An inward-pointing derivative on each face strip forces a box maximum to be interior. -/
theorem inward_box_exists_max {F : ℝ × ℝ → ℝ} {b η : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hηb : η ≤ b) (hcont : Continuous F)
    (hxlo : ∀ v ∈ Icc (-b) b, ∀ t ∈ Ioo (-b) (-b + η), 0 < deriv (fun u => F (u,v)) t)
    (hxhi : ∀ v ∈ Icc (-b) b, ∀ t ∈ Ioo (b - η) b, deriv (fun u => F (u,v)) t < 0)
    (hylo : ∀ u ∈ Icc (-b) b, ∀ t ∈ Ioo (-b) (-b + η), 0 < deriv (fun v => F (u,v)) t)
    (hyhi : ∀ u ∈ Icc (-b) b, ∀ t ∈ Ioo (b - η) b, deriv (fun v => F (u,v)) t < 0) :
    ∃ p ∈ Ioo (-b) b ×ˢ Ioo (-b) b, IsMaxOn F (Icc (-b) b ×ˢ Icc (-b) b) p := by
  have hc : IsCompact (Icc (-b) b ×ˢ Icc (-b) b) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (-b) b ×ˢ Icc (-b) b).Nonempty := ⟨(0,0), ⟨by constructor <;> linarith, by constructor <;> linarith⟩⟩
  obtain ⟨⟨x,y⟩, hp, hmax⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  have hx : x ∈ Icc (-b) b := hp.1
  have hy : y ∈ Icc (-b) b := hp.2
  have hc1 : Continuous (fun u : ℝ => F (u,y)) := hcont.comp (continuous_id.prodMk continuous_const)
  have hc2 : Continuous (fun v : ℝ => F (x,v)) := hcont.comp (continuous_const.prodMk continuous_id)
  have hLo (g : ℝ → ℝ) (hg : Continuous g) (hd : ∀ t ∈ Ioo (-b) (-b + η), 0 < deriv g t) :
      g (-b) < g (-b + η) := by
    have hs := strictMonoOn_of_deriv_pos (convex_Icc (-b) (-b + η)) hg.continuousOn (by
      rw [interior_Icc]; exact hd)
    exact hs ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hHi (g : ℝ → ℝ) (hg : Continuous g) (hd : ∀ t ∈ Ioo (b-η) b, deriv g t < 0) :
      g b < g (b-η) := by
    have hs := strictAntiOn_of_deriv_neg (convex_Icc (b-η) b) hg.continuousOn (by
      rw [interior_Icc]; exact hd)
    exact hs ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hmb : (-b + η) ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
  have hpb : (b-η) ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
  have hxl : -b < x := lt_of_le_of_ne hx.1 (fun h => by
    have hm : F (-b+η,y) ≤ F (x,y) := hmax (show (-b+η, y) ∈ Icc (-b) b ×ˢ Icc (-b) b from ⟨hmb,hy⟩)
    rw [← h] at hm
    exact (not_lt_of_ge hm) (hLo _ hc1 (hxlo y hy)))
  have hxh : x < b := lt_of_le_of_ne hx.2 (fun h => by
    have hm : F (b-η,y) ≤ F (x,y) := hmax (show (b-η, y) ∈ Icc (-b) b ×ˢ Icc (-b) b from ⟨hpb,hy⟩)
    rw [h] at hm
    exact (not_lt_of_ge hm) (hHi _ hc1 (hxhi y hy)))
  have hyl : -b < y := lt_of_le_of_ne hy.1 (fun h => by
    have hm : F (x,-b+η) ≤ F (x,y) := hmax (show (x,-b+η) ∈ Icc (-b) b ×ˢ Icc (-b) b from ⟨hx,hmb⟩)
    rw [← h] at hm
    exact (not_lt_of_ge hm) (hLo _ hc2 (hylo x hx)))
  have hyh : y < b := lt_of_le_of_ne hy.2 (fun h => by
    have hm : F (x,b-η) ≤ F (x,y) := hmax (show (x,b-η) ∈ Icc (-b) b ×ˢ Icc (-b) b from ⟨hx,hpb⟩)
    rw [h] at hm
    exact (not_lt_of_ge hm) (hHi _ hc2 (hyhi x hx)))
  exact ⟨(x,y), ⟨⟨hxl,hxh⟩,⟨hyl,hyh⟩⟩, hmax⟩

namespace GmmModes

/-- The exact 120-degree directions sum to zero and form a tight frame. -/
theorem double_triangle_exact_geometry (x y : ℝ) :
    let t := Real.pi - Real.pi / 3
    let A := Real.cos 0 * x + Real.sin 0 * y
    let B := Real.cos t * x + Real.sin t * y
    let C := Real.cos (-t) * x + Real.sin (-t) * y
    A+B+C = 0 ∧ A^2+B^2+C^2 = (3/2:ℝ)*(x^2+y^2) := by
  dsimp
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_zero, Real.sin_zero]
  constructor
  · ring
  · have h : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
    linear_combination (y^2/2) * h

private noncomputable def dtKernel (x : ℝ) : ℝ := Real.exp (-(1/2 : ℝ) * x^2)

private lemma dtKernel_deriv (x : ℝ) : HasDerivAt dtKernel (-x * dtKernel x) x := by
  have h : HasDerivAt (fun t : ℝ => -(1/2 : ℝ) * t^2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (-(1/2 : ℝ))) using 1; norm_num; ring
  unfold dtKernel
  simpa only [mul_comm] using h.exp

private lemma dt_energy_anti : AntitoneOn (fun t : ℝ => t^2 * dtKernel t) (Ici (22/5)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (by unfold dtKernel; fun_prop) ?_ ?_
  · intro t _
    exact ((hasDerivAt_pow 2 t).mul (dtKernel_deriv t)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : (22/5 : ℝ) < t := ht
    have hD : HasDerivAt (fun z : ℝ => z^2 * dtKernel z) (t * (2 - t^2) * dtKernel t) t := by
      convert (hasDerivAt_pow 2 t).mul (dtKernel_deriv t) using 1; norm_num; ring
    rw [hD.deriv]
    have hpoly : t * (2 - t^2) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
      nlinarith [sq_nonneg (t - 22/5)]
    exact mul_nonpos_of_nonpos_of_nonneg hpoly (Real.exp_pos _).le

private lemma dt_energy_point (n : ℕ) (hn : 1 ≤ n) (u : ℝ)
    (hu : (22/5 : ℝ) * (n : ℝ) ≤ |u|) : u^2 * dtKernel u ≤ (1/800 : ℝ)^n := by
  let d : ℝ := 22/5
  let z : ℝ := n
  have hz : 1 ≤ z := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast hn
  have hd : 0 < d := by norm_num [d]
  have hd1 : 1 ≤ d^2 := by norm_num [d]
  have hdz : d ≤ d*z := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hz)]
  have hmono := dt_energy_anti (show d*z ∈ Ici (22/5) from hdz)
    (show |u| ∈ Ici (22/5) from le_trans hdz hu) hu
  have hsym : dtKernel |u| = dtKernel u := by simp [dtKernel, sq_abs]
  change |u|^2 * dtKernel |u| ≤ (d*z)^2 * dtKernel (d*z) at hmono
  rw [sq_abs, hsym] at hmono
  refine hmono.trans ?_
  have hE : d^2 * dtKernel d ≤ 1/800 := by
    have hS : d^2 * 800 ≤ Real.exp (d^2 / 2) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show 0 ≤ d^2 / 2 by positivity) 17)
      norm_num [d, Finset.sum_range_succ, Nat.factorial]
    have harg : -(1/2 : ℝ) * d^2 = -(d^2/2) := by ring
    rw [dtKernel, harg, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith
  have hzexp : z ≤ Real.exp (z-1) := by linarith [Real.add_one_le_exp (z-1)]
  have hzexp2 : z^2 ≤ Real.exp (2*(z-1)) := by
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ z) hzexp 2
    rwa [pow_two (Real.exp _), ← Real.exp_add, show (z-1)+(z-1)=2*(z-1) by ring] at hs
  have hd2 : (4 : ℝ) ≤ d^2 := by norm_num [d]
  have harg : 2*(z-1) - (1/2 : ℝ)*(d*z)^2 ≤ z * (-(1/2:ℝ)*d^2) := by
    have hp : 0 ≤ (z-1) * (d^2*z/2 - 2) := by
      apply mul_nonneg (sub_nonneg.mpr hz)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd2) (sub_nonneg.mpr hz)]
    nlinarith
  have hdk : d^2 ≤ (d^2)^n := by simpa using pow_le_pow_right₀ hd1 hn
  calc (d*z)^2 * dtKernel (d*z) = d^2 * (z^2 * dtKernel (d*z)) := by ring
    _ ≤ d^2 * (Real.exp (2*(z-1)) * dtKernel (d*z)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzexp2 (Real.exp_pos _).le) (sq_nonneg _)
    _ = d^2 * Real.exp (2*(z-1) - (1/2:ℝ)*(d*z)^2) := by simp [dtKernel, sub_eq_add_neg, Real.exp_add]
    _ ≤ d^2 * Real.exp (z * (-(1/2:ℝ)*d^2)) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (sq_nonneg _)
    _ = d^2 * dtKernel d ^ n := by rw [dtKernel, show z = (n:ℝ) by rfl, Real.exp_nat_mul]
    _ ≤ (d^2)^n * dtKernel d ^ n := mul_le_mul_of_nonneg_right hdk (pow_nonneg (Real.exp_pos _).le _)
    _ = (d^2 * dtKernel d)^n := by rw [mul_pow]
    _ ≤ (1/800 : ℝ)^n := pow_le_pow_left₀ (by unfold dtKernel; positivity) hE n

private lemma dt_geom_finset (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (S : Finset ℕ)
    (hzero : 0 ∉ S) : ∑ n ∈ S, q^n ≤ q / (1-q) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hsum := summable_geometric_of_norm_lt_one hnorm
  have h := hsum.sum_le_tsum (insert 0 S) (fun n _ => pow_nonneg hq0 n)
  rw [Finset.sum_insert hzero, pow_zero, tsum_geometric_of_lt_one hq0 hq1] at h
  have he : (1-q)⁻¹ - 1 = q / (1-q) := by field_simp; ring
  linarith

private lemma dt_geom_int (J : Finset ℤ) (hzero : 0 ∉ J) :
    ∑ j ∈ J, (1/800 : ℝ)^j.natAbs ≤ 2/799 := by
  let q : ℝ := 1/800
  let P := J.filter (fun j => 0 ≤ j)
  let N := J.filter (fun j => ¬0 ≤ j)
  have hbound (S : Finset ℤ) (hSJ : S ⊆ J) (hi : Set.InjOn Int.natAbs (S : Set ℤ)) :
      ∑ j ∈ S, q^j.natAbs ≤ q/(1-q) := by
    rw [← Finset.sum_image (f := fun n : ℕ => q ^ n) hi]
    apply dt_geom_finset q (by norm_num [q]) (by norm_num [q])
    intro h
    obtain ⟨j, hj, hj0⟩ := Finset.mem_image.mp h
    exact hzero (show 0 ∈ J by simpa [show j=0 by omega] using hSJ hj)
  have hP : ∑ j ∈ P, q^j.natAbs ≤ q/(1-q) := by
    apply hbound P (Finset.filter_subset _ _)
    intro i hi j hj h
    have i0 := (Finset.mem_filter.mp (show i ∈ P from hi)).2
    have j0 := (Finset.mem_filter.mp (show j ∈ P from hj)).2
    have hR := congrArg (fun w : ℕ => (w : ℤ)) h
    change (i.natAbs : ℤ) = (j.natAbs : ℤ) at hR
    simpa only [Int.natCast_natAbs, abs_of_nonneg i0, abs_of_nonneg j0] using hR
  have hN : ∑ j ∈ N, q^j.natAbs ≤ q/(1-q) := by
    apply hbound N (Finset.filter_subset _ _)
    intro i hi j hj h
    have i0 := lt_of_not_ge (Finset.mem_filter.mp (show i ∈ N from hi)).2
    have j0 := lt_of_not_ge (Finset.mem_filter.mp (show j ∈ N from hj)).2
    have hR := congrArg (fun w : ℕ => (w : ℤ)) h
    change (i.natAbs : ℤ) = (j.natAbs : ℤ) at hR
    simpa only [Int.natCast_natAbs, abs_of_neg i0, abs_of_neg j0, neg_inj] using hR
  have hs := Finset.sum_filter_add_sum_filter_not J (fun j : ℤ => 0 ≤ j) (fun j : ℤ => q^j.natAbs)
  change (∑ j ∈ P, q^j.natAbs) + (∑ j ∈ N, q^j.natAbs) = ∑ j ∈ J, q^j.natAbs at hs
  have hq : q/(1-q) = 1/799 := by norm_num [q]
  change (∑ j ∈ J, q^j.natAbs) ≤ 2/799
  linarith

/-- Bounds the remote terms' curvature and gradient uniformly in the finite index set. -/
theorem double_triangle_lattice_tails (J : Finset ℤ) (u : ℤ → ℝ) (hzero : 0 ∉ J)
    (hfar : ∀ j ∈ J, (22/5 : ℝ) * (j.natAbs : ℝ) ≤ |u j|) :
    (∑ j ∈ J, (u j)^2 * Real.exp (-(1/2 : ℝ) * (u j)^2)) ≤ 2/799 ∧
    (∑ j ∈ J, |u j| * Real.exp (-(1/2 : ℝ) * (u j)^2)) ≤ 5/8789 := by
  change (∑ j ∈ J, (u j)^2 * dtKernel (u j)) ≤ 2/799 ∧ (∑ j ∈ J, |u j| * dtKernel (u j)) ≤ 5/8789
  have hnat (j : ℤ) (hj : j ∈ J) : 1 ≤ j.natAbs := by
    have hj' : j ≠ 0 := fun h => hzero (h ▸ hj)
    exact Int.natAbs_pos.mpr hj'
  have he : (∑ j ∈ J, (u j)^2 * dtKernel (u j)) ≤ 2/799 := by
    refine le_trans (Finset.sum_le_sum fun j hj => dt_energy_point j.natAbs (hnat j hj) (u j) (hfar j hj)) (dt_geom_int J hzero)
  refine ⟨he, ?_⟩
  have hg (j : ℤ) (hj : j ∈ J) : |u j| * dtKernel (u j) ≤ (5/22 : ℝ) * ((u j)^2 * dtKernel (u j)) := by
    have hn : (1 : ℝ) ≤ (j.natAbs : ℝ) := by exact_mod_cast hnat j hj
    have h := hfar j hj
    have ha : (22/5 : ℝ) ≤ |u j| := by linarith
    have hpoly : |u j| ≤ (5/22 : ℝ) * (u j)^2 := by
      nlinarith [sq_abs (u j), mul_nonneg (abs_nonneg (u j)) (sub_nonneg.mpr ha)]
    have hk := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-(1/2:ℝ)*(u j)^2)).le
    unfold dtKernel
    nlinarith only [hk]
  calc (∑ j ∈ J, |u j| * dtKernel (u j)) ≤ ∑ j ∈ J, (5/22 : ℝ) * ((u j)^2 * dtKernel (u j)) := Finset.sum_le_sum hg
    _ = (5/22 : ℝ) * ∑ j ∈ J, (u j)^2 * dtKernel (u j) := by rw [Finset.mul_sum]
    _ ≤ 5/8789 := by linarith

end GmmModes

theorem double_triangle_lattice_tails (J : Finset ℤ) (u : ℤ → ℝ) (hzero : 0 ∉ J)
    (hfar : ∀ j ∈ J, (22/5 : ℝ) * (j.natAbs : ℝ) ≤ |u j|) :
    (∑ j ∈ J, (u j)^2 * Real.exp (-(1/2 : ℝ) * (u j)^2)) ≤ 2/799 ∧
    (∑ j ∈ J, |u j| * Real.exp (-(1/2 : ℝ) * (u j)^2)) ≤ 5/8789 :=
  GmmModes.double_triangle_lattice_tails J u hzero hfar
