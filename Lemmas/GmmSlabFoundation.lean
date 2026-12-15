module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmModes

abbrev Pt2 := ℝ × ℝ

def distSq (x y : Pt2) : ℝ :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

def closedDisk (p : Pt2) (r : ℝ) : Set Pt2 :=
  {y | distSq y p ≤ r ^ 2}

def IsStrictLocalMax (f : Pt2 → ℝ) (z : Pt2) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ y : Pt2, y ≠ z → distSq y z < r ^ 2 → f y < f z

def HasAtLeastModes (f : Pt2 → ℝ) (N : ℕ) : Prop :=
  ∃ pts : Fin N → Pt2, Function.Injective pts ∧ ∀ j : Fin N, IsStrictLocalMax f (pts j)

def IsStronglyConcaveOn (f : Pt2 → ℝ) (s : Set Pt2) (c : ℝ) : Prop :=
  0 < c ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) ≥
      (1 - t) * f x + t * f y + (c / 2) * t * (1 - t) * distSq x y

structure Covariance2D where
  s11 : ℝ
  s12 : ℝ
  s22 : ℝ
  pos_s11 : 0 < s11
  pos_det : 0 < s11 * s22 - s12 ^ 2

def Covariance2D.det (C : Covariance2D) : ℝ :=
  C.s11 * C.s22 - C.s12 ^ 2

noncomputable def gaussian2D (μ : Pt2) (C : Covariance2D) (x : Pt2) : ℝ :=
  (1 / (2 * Real.pi * Real.sqrt C.det)) *
    Real.exp (-((C.s22 * (x.1 - μ.1) ^ 2 - 2 * C.s12 * (x.1 - μ.1) * (x.2 - μ.2) +
      C.s11 * (x.2 - μ.2) ^ 2) / (2 * C.det)))

structure EqualWeightGMM2D (k : ℕ) where
  means : Fin k → Pt2
  covs : Fin k → Covariance2D

noncomputable def gmmDensity {k : ℕ} (M : EqualWeightGMM2D k) (x : Pt2) : ℝ :=
  (1 / (k : ℝ)) * ∑ i : Fin k, gaussian2D (M.means i) (M.covs i) x

structure Slab2D where
  angle : ℝ
  offset : ℝ

noncomputable def slabDensity {k : ℕ} (S : Fin k → Slab2D) (x : Pt2) : ℝ :=
  ∑ i : Fin k, Real.exp (-(1 / 2 : ℝ) *
    (Real.cos (S i).angle * x.1 + Real.sin (S i).angle * x.2 - (S i).offset) ^ 2)

end GmmModes

open GmmModes




set_option autoImplicit false

namespace GmmModes

lemma distSq_nonneg (x y : Pt2) : 0 ≤ distSq x y := by
  unfold distSq
  positivity

lemma distSq_comm (x y : Pt2) : distSq x y = distSq y x := by
  unfold distSq
  ring

lemma distSq_eq_zero (x y : Pt2) : distSq x y = 0 ↔ x = y := by
  unfold distSq
  constructor
  · intro h
    have h1 : (x.1 - y.1) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    have h2 : (x.2 - y.2) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    rw [sq_eq_zero_iff, sub_eq_zero] at h1 h2
    exact Prod.ext h1 h2
  · rintro rfl
    ring

lemma distSq_pos_of_ne {x y : Pt2} (h : x ≠ y) : 0 < distSq x y :=
  lt_of_le_of_ne (distSq_nonneg x y) (fun h0 => h ((distSq_eq_zero x y).mp h0.symm))

lemma distSq_triangle (x y z : Pt2) :
    Real.sqrt (distSq x z) ≤ Real.sqrt (distSq x y) + Real.sqrt (distSq y z) := by
  have ha : 0 ≤ Real.sqrt (distSq x y) := Real.sqrt_nonneg _
  have hb : 0 ≤ Real.sqrt (distSq y z) := Real.sqrt_nonneg _
  rw [Real.sqrt_le_left (add_nonneg ha hb)]
  have hsa : Real.sqrt (distSq x y) ^ 2 = distSq x y := Real.sq_sqrt (distSq_nonneg x y)
  have hsb : Real.sqrt (distSq y z) ^ 2 = distSq y z := Real.sq_sqrt (distSq_nonneg y z)
  have hcs : ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) ^ 2 ≤
      distSq x y * distSq y z := by
    unfold distSq
    nlinarith [sq_nonneg ((x.1 - y.1) * (y.2 - z.2) - (x.2 - y.2) * (y.1 - z.1))]
  have hsqab : (Real.sqrt (distSq x y) * Real.sqrt (distSq y z)) ^ 2 = distSq x y * distSq y z := by
    rw [mul_pow, hsa, hsb]
  have hprod : ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) ≤
      Real.sqrt (distSq x y) * Real.sqrt (distSq y z) := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (Real.sqrt (distSq x y) * Real.sqrt (distSq y z) -
      ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)))]
  have hexp : distSq x z = distSq x y + distSq y z +
      2 * ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) := by
    unfold distSq
    ring
  nlinarith [hsa, hsb, hprod, hexp]

lemma distSq_seg_eq (x y p : Pt2) (t : ℝ) :
    distSq ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) p =
      (1 - t) * distSq x p + t * distSq y p - t * (1 - t) * distSq x y := by
  unfold distSq
  ring

lemma seg_mem_closedDisk {x y p : Pt2} {r t : ℝ}
    (hx : x ∈ closedDisk p r) (hy : y ∈ closedDisk p r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) ∈ closedDisk p r := by
  show distSq _ p ≤ r ^ 2
  rw [distSq_seg_eq]
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h2 : 0 ≤ t * (1 - t) * distSq x y := mul_nonneg (mul_nonneg ht0 h1) (distSq_nonneg x y)
  have h3 : (1 - t) * distSq x p + t * distSq y p ≤ r ^ 2 := by
    nlinarith [show distSq x p ≤ r ^ 2 from hx, show distSq y p ≤ r ^ 2 from hy]
  linarith

lemma continuous_distSq_left (p : Pt2) : Continuous (fun y : Pt2 => distSq y p) := by
  unfold distSq
  fun_prop

lemma isClosed_closedDisk (p : Pt2) (r : ℝ) : IsClosed (closedDisk p r) :=
  isClosed_Iic.preimage (continuous_distSq_left p)

lemma isCompact_closedDisk (p : Pt2) (r : ℝ) (hr : 0 ≤ r) : IsCompact (closedDisk p r) := by
  have hsub : closedDisk p r ⊆ Set.Icc (p.1 - r) (p.1 + r) ×ˢ Set.Icc (p.2 - r) (p.2 + r) := by
    intro y hy
    have hsq1 : (y.1 - p.1) ^ 2 ≤ r ^ 2 := by
      have : distSq y p ≤ r ^ 2 := hy
      unfold distSq at this
      nlinarith [sq_nonneg (y.2 - p.2)]
    have hsq2 : (y.2 - p.2) ^ 2 ≤ r ^ 2 := by
      have : distSq y p ≤ r ^ 2 := hy
      unfold distSq at this
      nlinarith [sq_nonneg (y.1 - p.1)]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_closedDisk p r) hsub

lemma isCompact_circle (p : Pt2) (r : ℝ) (hr : 0 ≤ r) :
    IsCompact {y : Pt2 | distSq y p = r ^ 2} := by
  have hclosed : IsClosed {y : Pt2 | distSq y p = r ^ 2} :=
    isClosed_singleton.preimage (continuous_distSq_left p)
  have hsub : {y : Pt2 | distSq y p = r ^ 2} ⊆ closedDisk p r := by
    intro y hy
    show distSq y p ≤ r ^ 2
    linarith [show distSq y p = r ^ 2 from hy]
  exact (isCompact_closedDisk p r hr).of_isClosed_subset hclosed hsub

lemma center_mem_closedDisk (p : Pt2) (r : ℝ) : p ∈ closedDisk p r := by
  show distSq p p ≤ r ^ 2
  rw [(distSq_eq_zero p p).mpr rfl]
  exact sq_nonneg r

lemma boundary_gap_of_lt {f : Pt2 → ℝ} {p : Pt2} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedDisk p r))
    (hbdy : ∀ y : Pt2, distSq y p = r ^ 2 → f y < f p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Pt2, distSq y p = r ^ 2 → f y ≤ f p - δ := by
  let S : Set Pt2 := {y : Pt2 | distSq y p = r ^ 2}
  have hSsub : S ⊆ closedDisk p r := fun y hy => le_of_eq hy
  have hSne : S.Nonempty := ⟨(p.1 + r, p.2), by show distSq _ p = r ^ 2; unfold distSq; ring⟩
  have hScmp : IsCompact S := isCompact_circle p r hr.le
  obtain ⟨y0, hy0mem, hy0max⟩ := hScmp.exists_isMaxOn hSne (hf.mono hSsub)
  refine ⟨f p - f y0, sub_pos.mpr (hbdy y0 hy0mem), ?_⟩
  intro y hy
  have hy_le : f y ≤ f y0 := hy0max hy
  linarith

lemma strict_local_max_of_strongly_concave_disk {f : Pt2 → ℝ} {p : Pt2} {r c : ℝ}
    (hr : 0 < r) (hf : ContinuousOn f (closedDisk p r))
    (hconc : IsStronglyConcaveOn f (closedDisk p r) c)
    (hbdy : ∀ y : Pt2, distSq y p = r ^ 2 → f y < f p) :
    ∃ z : Pt2, distSq z p < r ^ 2 ∧ IsStrictLocalMax f z := by
  have hcmp := isCompact_closedDisk p r hr.le
  obtain ⟨z, hz_mem, hz_max⟩ := hcmp.exists_isMaxOn ⟨p, center_mem_closedDisk p r⟩ hf
  have hz_lt : distSq z p < r ^ 2 := by
    refine lt_of_le_of_ne hz_mem ?_
    intro heq
    have h1 : f z < f p := hbdy z heq
    have h2 : f p ≤ f z := hz_max (center_mem_closedDisk p r)
    linarith
  have hstrict : ∀ y ∈ closedDisk p r, y ≠ z → f y < f z := by
    intro y hy hne
    let mid : Pt2 := ((1 - (1 / 2 : ℝ)) * z.1 + (1 / 2 : ℝ) * y.1,
      (1 - (1 / 2 : ℝ)) * z.2 + (1 / 2 : ℝ) * y.2)
    have hmid_mem : mid ∈ closedDisk p r :=
      seg_mem_closedDisk hz_mem hy (by norm_num) (by norm_num)
    have hmid_le : f mid ≤ f z := hz_max hmid_mem
    have hsc := hconc.2 z hz_mem y hy (1 / 2) (by norm_num) (by norm_num)
    have hdist : 0 < distSq z y := distSq_pos_of_ne hne.symm
    have hbound : f mid ≥ (1 - (1 / 2 : ℝ)) * f z + (1 / 2 : ℝ) * f y +
        (c / 2) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * distSq z y := hsc
    nlinarith [hconc.1]
  let ε : ℝ := r - Real.sqrt (distSq z p)
  have hsqrt_lt : Real.sqrt (distSq z p) < r := by
    rw [Real.sqrt_lt' hr]
    exact hz_lt
  have hε : 0 < ε := sub_pos.mpr hsqrt_lt
  refine ⟨z, hz_lt, ε, hε, ?_⟩
  intro y hy_ne hy_ball
  have hy_sqrt : Real.sqrt (distSq y z) < ε := by
    rw [Real.sqrt_lt' hε]
    exact hy_ball
  have hy_disk : y ∈ closedDisk p r := by
    show distSq y p ≤ r ^ 2
    have htri := distSq_triangle y z p
    have hsqrt_p : Real.sqrt (distSq y p) < r := by
      have : Real.sqrt (distSq y z) + Real.sqrt (distSq z p) < r := by linarith [hy_sqrt]
      linarith
    have hsq : distSq y p ≤ r ^ 2 := by
      have hn : 0 ≤ Real.sqrt (distSq y p) := Real.sqrt_nonneg _
      have hs : Real.sqrt (distSq y p) ^ 2 = distSq y p := Real.sq_sqrt (distSq_nonneg y p)
      nlinarith
    exact hsq
  exact hstrict y hy_disk hy_ne

lemma hasAtLeastModes_of_disjoint_disks {f : Pt2 → ℝ} (N : ℕ)
    (p : Fin N → Pt2) (r : Fin N → ℝ) (hr : ∀ j, 0 < r j) (c : Fin N → ℝ)
    (hdisj : ∀ j1 j2, j1 ≠ j2 → (r j1 + r j2) ^ 2 < distSq (p j1) (p j2))
    (hcont : ∀ j, ContinuousOn f (closedDisk (p j) (r j)))
    (hconc : ∀ j, IsStronglyConcaveOn f (closedDisk (p j) (r j)) (c j))
    (hbdy : ∀ j, ∀ y : Pt2, distSq y (p j) = (r j) ^ 2 → f y < f (p j)) :
    HasAtLeastModes f N := by
  have hex : ∀ j : Fin N, ∃ z : Pt2, distSq z (p j) < (r j) ^ 2 ∧ IsStrictLocalMax f z :=
    fun j => strict_local_max_of_strongly_concave_disk (hr j) (hcont j) (hconc j) (hbdy j)
  refine ⟨fun j => Classical.choose (hex j), ?_, fun j => (Classical.choose_spec (hex j)).2⟩
  intro j1 j2 heq
  by_contra hne
  have hz1 : distSq (Classical.choose (hex j1)) (p j1) < (r j1) ^ 2 :=
    (Classical.choose_spec (hex j1)).1
  have hz2 : distSq (Classical.choose (hex j2)) (p j2) < (r j2) ^ 2 :=
    (Classical.choose_spec (hex j2)).1
  have hs1 : Real.sqrt (distSq (p j1) (Classical.choose (hex j1))) < r j1 := by
    rw [distSq_comm, Real.sqrt_lt' (hr j1)]
    exact hz1
  have hs2 : Real.sqrt (distSq (Classical.choose (hex j2)) (p j2)) < r j2 := by
    rw [Real.sqrt_lt' (hr j2)]
    exact hz2
  have htri := distSq_triangle (p j1) (Classical.choose (hex j1)) (p j2)
  dsimp only at heq
  rw [← heq] at hs2
  have hsum : Real.sqrt (distSq (p j1) (p j2)) < r j1 + r j2 := by linarith
  have hsq : distSq (p j1) (p j2) < (r j1 + r j2) ^ 2 := by
    have hn : 0 ≤ Real.sqrt (distSq (p j1) (p j2)) := Real.sqrt_nonneg _
    have hs : Real.sqrt (distSq (p j1) (p j2)) ^ 2 = distSq (p j1) (p j2) :=
      Real.sq_sqrt (distSq_nonneg (p j1) (p j2))
    nlinarith
  exact absurd (hdisj j1 j2 hne) (not_lt.mpr hsq.le)

lemma convexOn_Icc_of_deriv2_nonneg {θ θ' θ'' : ℝ → ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt θ (θ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt θ' (θ'' t) t)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ θ'' t) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) θ := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) (f' := θ') (f'' := θ'') ?_ ?_ ?_ ?_
  · intro t ht
    exact (h1 t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (h1 t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact (h2 t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact hnn t (interior_subset ht)

lemma strongly_concave_of_deriv2_le {K : ℝ}
    {φ φ' φ'' : ℝ → ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ'' t ≤ -K) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      φ t ≥ (1 - t) * φ 0 + t * φ 1 + (K / 2) * t * (1 - t) := by
  let θ : ℝ → ℝ := fun t => -φ t - (K / 2) * t ^ 2
  let θ' : ℝ → ℝ := fun t => -φ' t - K * t
  let θ'' : ℝ → ℝ := fun t => -φ'' t - K
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) θ := by
    refine convexOn_Icc_of_deriv2_nonneg (θ' := θ') (θ'' := θ'') ?_ ?_ ?_
    · intro t ht
      have hkt : HasDerivAt (fun u : ℝ => (K / 2) * u ^ 2) ((K / 2) * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (K / 2))
      have hsub := (h1 t ht).neg.sub hkt
      convert hsub using 1
      dsimp [θ']
      ring
    · intro t ht
      have hkt : HasDerivAt (fun u : ℝ => K * u) K t := by
        simpa using ((hasDerivAt_id t).const_mul K)
      exact (h2 t ht).neg.sub hkt
    · intro t ht
      have := hle t ht
      dsimp [θ'']
      linarith
  intro t ht0 ht1
  have hcv := hconv.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, zero_add, mul_zero, sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow, θ] at hcv
  linarith

lemma strongly_concave_add_of_deriv2_bound {f h : Pt2 → ℝ} {s : Set Pt2} {c ε : ℝ}
    (hf : IsStronglyConcaveOn f s c) (hε : ε < c)
    (hh : ∀ x ∈ s, ∀ y ∈ s, ∃ ψ' ψ'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun u => h ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)) (ψ' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ ε * distSq x y)) :
    IsStronglyConcaveOn (fun x => f x + h x) s (c - ε) := by
  refine ⟨sub_pos.mpr hε, ?_⟩
  intro x hx y hy t ht0 ht1
  obtain ⟨ψ', ψ'', h1, h2, hle⟩ := hh x hx y hy
  let θ : ℝ → ℝ := fun u =>
    (ε * distSq x y / 2) * u ^ 2 -
      h ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)
  let θ' : ℝ → ℝ := fun u => ε * distSq x y * u - ψ' u
  let θ'' : ℝ → ℝ := fun u => ε * distSq x y - ψ'' u
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) θ := by
    refine convexOn_Icc_of_deriv2_nonneg (θ' := θ') (θ'' := θ'') ?_ ?_ ?_
    · intro u hu
      have hkt : HasDerivAt (fun v : ℝ => (ε * distSq x y / 2) * v ^ 2)
          ((ε * distSq x y / 2) * (2 * u)) u := by
        simpa using ((hasDerivAt_pow 2 u).const_mul (ε * distSq x y / 2))
      have hsub := hkt.sub (h1 u hu)
      convert hsub using 1
      dsimp [θ']
      ring
    · intro u hu
      have hkt : HasDerivAt (fun v : ℝ => ε * distSq x y * v) (ε * distSq x y) u := by
        simpa using ((hasDerivAt_id u).const_mul (ε * distSq x y))
      exact hkt.sub (h2 u hu)
    · intro u hu
      have := hle u hu
      dsimp [θ'']
      linarith
  have hcv := hconv.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, zero_add, add_zero, sub_zero, sub_self, zero_mul, one_mul, mul_zero,
    mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, θ] at hcv
  have hfx := hf.2 x hx y hy t ht0 ht1
  linarith

end GmmModes




set_option autoImplicit false

namespace GmmModes

noncomputable def cigarCov (θ σ : ℝ) (hσ : 0 < σ) : Covariance2D where
  s11 := σ ^ 2 * (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2
  s12 := (1 - σ ^ 2) * Real.cos θ * Real.sin θ
  s22 := σ ^ 2 * (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2
  pos_s11 := by
    have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    by_cases hs : Real.sin θ = 0
    · have hc : (Real.cos θ) ^ 2 = 1 := by nlinarith only [hsc, hs]
      have hnon : 0 ≤ σ ^ 2 * (Real.sin θ) ^ 2 := by positivity
      linarith
    · have hs2 : 0 < (Real.sin θ) ^ 2 := sq_pos_of_ne_zero hs
      have hsig2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
      have hm : 0 < σ ^ 2 * (Real.sin θ) ^ 2 := mul_pos hsig2 hs2
      have hcn : 0 ≤ (Real.cos θ) ^ 2 := sq_nonneg _
      linarith
  pos_det := by
    have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have heq : (σ ^ 2 * (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) *
        (σ ^ 2 * (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) -
        ((1 - σ ^ 2) * Real.cos θ * Real.sin θ) ^ 2 =
        σ ^ 2 * ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) ^ 2 := by ring
    rw [heq, hsc]
    have hsig2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    linarith

lemma cigarCov_det (θ σ : ℝ) (hσ : 0 < σ) : (cigarCov θ σ hσ).det = σ ^ 2 := by
  unfold Covariance2D.det cigarCov
  dsimp only
  have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have heq : (σ ^ 2 * (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) *
      (σ ^ 2 * (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) -
      ((1 - σ ^ 2) * Real.cos θ * Real.sin θ) ^ 2 =
      σ ^ 2 * ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) ^ 2 := by ring
  rw [heq, hsc]
  ring

noncomputable def liftedMean (s : Slab2D) (σ : ℝ) : Pt2 :=
  (s.offset * Real.cos s.angle - σ * Real.sin s.angle,
   s.offset * Real.sin s.angle + σ * Real.cos s.angle)

noncomputable def liftedGMM {k : ℕ} (S : Fin k → Slab2D) (σ : ℝ) (hσ : 0 < σ) :
    EqualWeightGMM2D k where
  means i := liftedMean (S i) σ
  covs i := cigarCov (S i).angle σ hσ

noncomputable def normProj (s : Slab2D) (x : Pt2) : ℝ :=
  Real.cos s.angle * x.1 + Real.sin s.angle * x.2 - s.offset

noncomputable def tangProj (s : Slab2D) (x : Pt2) : ℝ :=
  -Real.sin s.angle * x.1 + Real.cos s.angle * x.2

noncomputable def quadLifted (s : Slab2D) (σ : ℝ) (x : Pt2) : ℝ :=
  (normProj s x) ^ 2 / 2 + (tangProj s x - σ) ^ 2 / (2 * σ ^ 2)

noncomputable def rawSum {k : ℕ} (S : Fin k → Slab2D) (σ : ℝ) (x : Pt2) : ℝ :=
  ∑ i : Fin k, Real.exp (-(quadLifted (S i) σ x))

noncomputable def slabTerm (s : Slab2D) (x : Pt2) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * (normProj s x) ^ 2)

noncomputable def coreFactor (s : Slab2D) (σ : ℝ) (x : Pt2) : ℝ :=
  Real.exp (tangProj s x / σ - (tangProj s x) ^ 2 / (2 * σ ^ 2))

lemma quadLifted_eq_core (s : Slab2D) (σ : ℝ) (hσ : σ ≠ 0) (x : Pt2) :
    -(quadLifted s σ x) =
      -(1 / 2 : ℝ) * (normProj s x) ^ 2 +
        (-(1 / 2 : ℝ) + (tangProj s x / σ - (tangProj s x) ^ 2 / (2 * σ ^ 2))) := by
  unfold quadLifted
  field_simp [hσ]
  ring

lemma norm_tang_sq (θ dx dy : ℝ) :
    (Real.cos θ * dx + Real.sin θ * dy) ^ 2 + (-Real.sin θ * dx + Real.cos θ * dy) ^ 2 =
      dx ^ 2 + dy ^ 2 := by
  have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc
    (Real.cos θ * dx + Real.sin θ * dy) ^ 2 + (-Real.sin θ * dx + Real.cos θ * dy) ^ 2
        = ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) * (dx ^ 2 + dy ^ 2) := by ring
    _ = dx ^ 2 + dy ^ 2 := by rw [hsc, one_mul]

lemma cigarCov_quad_eq (s : Slab2D) (σ : ℝ) (hσ : 0 < σ) (x : Pt2) :
    let C := cigarCov s.angle σ hσ
    let μ := liftedMean s σ
    (C.s22 * (x.1 - μ.1) ^ 2 - 2 * C.s12 * (x.1 - μ.1) * (x.2 - μ.2) +
      C.s11 * (x.2 - μ.2) ^ 2) / (2 * C.det) = quadLifted s σ x := by
  intro C μ
  rw [cigarCov_det]
  have hsc : (Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2 = 1 := Real.sin_sq_add_cos_sq s.angle
  have hu : Real.cos s.angle * (x.1 - μ.1) + Real.sin s.angle * (x.2 - μ.2) = normProj s x := by
    dsimp only [μ]
    unfold normProj liftedMean
    calc
      Real.cos s.angle * (x.1 - (s.offset * Real.cos s.angle - σ * Real.sin s.angle)) +
          Real.sin s.angle * (x.2 - (s.offset * Real.sin s.angle + σ * Real.cos s.angle))
          = Real.cos s.angle * x.1 + Real.sin s.angle * x.2 -
              s.offset * ((Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2) := by ring
      _ = Real.cos s.angle * x.1 + Real.sin s.angle * x.2 - s.offset := by rw [hsc, mul_one]
  have hv : -Real.sin s.angle * (x.1 - μ.1) + Real.cos s.angle * (x.2 - μ.2) = tangProj s x - σ := by
    dsimp only [μ]
    unfold tangProj liftedMean
    calc
      -Real.sin s.angle * (x.1 - (s.offset * Real.cos s.angle - σ * Real.sin s.angle)) +
          Real.cos s.angle * (x.2 - (s.offset * Real.sin s.angle + σ * Real.cos s.angle))
          = -Real.sin s.angle * x.1 + Real.cos s.angle * x.2 -
              σ * ((Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2) := by ring
      _ = -Real.sin s.angle * x.1 + Real.cos s.angle * x.2 - σ := by rw [hsc, mul_one]
  have hnum : C.s22 * (x.1 - μ.1) ^ 2 - 2 * C.s12 * (x.1 - μ.1) * (x.2 - μ.2) +
      C.s11 * (x.2 - μ.2) ^ 2 =
      σ ^ 2 * (Real.cos s.angle * (x.1 - μ.1) + Real.sin s.angle * (x.2 - μ.2)) ^ 2 +
        (-Real.sin s.angle * (x.1 - μ.1) + Real.cos s.angle * (x.2 - μ.2)) ^ 2 := by
    dsimp [C, cigarCov]
    ring
  rw [hnum, hu, hv]
  unfold quadLifted
  have hσne : σ ≠ 0 := hσ.ne'
  field_simp [hσne]

lemma gmmDensity_liftedGMM_eq {k : ℕ} (S : Fin k → Slab2D) (σ : ℝ) (hσ : 0 < σ) (x : Pt2) :
    gmmDensity (liftedGMM S σ hσ) x =
      (1 / ((k : ℝ) * (2 * Real.pi * σ))) * rawSum S σ x := by
  unfold gmmDensity liftedGMM gaussian2D rawSum
  dsimp only
  have hterm : ∀ i : Fin k,
      (1 / (2 * Real.pi * Real.sqrt (cigarCov (S i).angle σ hσ).det)) *
        Real.exp (-(( (cigarCov (S i).angle σ hσ).s22 * (x.1 - (liftedMean (S i) σ).1) ^ 2 -
          2 * (cigarCov (S i).angle σ hσ).s12 * (x.1 - (liftedMean (S i) σ).1) *
            (x.2 - (liftedMean (S i) σ).2) +
          (cigarCov (S i).angle σ hσ).s11 * (x.2 - (liftedMean (S i) σ).2) ^ 2) /
          (2 * (cigarCov (S i).angle σ hσ).det))) =
      (1 / (2 * Real.pi * σ)) * Real.exp (-(quadLifted (S i) σ x)) := by
    intro i
    rw [cigarCov_quad_eq (S i) σ hσ x, cigarCov_det, Real.sqrt_sq hσ.le]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

lemma rawSum_eq_exp_core {k : ℕ} (S : Fin k → Slab2D) (σ : ℝ) (hσ : σ ≠ 0) (x : Pt2) :
    rawSum S σ x =
      Real.exp (-(1 / 2 : ℝ)) * ∑ i : Fin k, slabTerm (S i) x * coreFactor (S i) σ x := by
  unfold rawSum slabTerm coreFactor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [quadLifted_eq_core (S i) σ hσ x, Real.exp_add, Real.exp_add]
  ring

lemma hasAtLeastModes_const_mul {f : Pt2 → ℝ} {A : ℝ} {N : ℕ} (hA : 0 < A)
    (hf : HasAtLeastModes f N) :
    HasAtLeastModes (fun x => A * f x) N := by
  rcases hf with ⟨pts, hinj, hmax⟩
  refine ⟨pts, hinj, fun j => ?_⟩
  rcases hmax j with ⟨r, hr, hlt⟩
  exact ⟨r, hr, fun y hy hball => mul_lt_mul_of_pos_left (hlt y hy hball) hA⟩

lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hexp_pos] at h1
  linarith

lemma abs_mul_exp_neg_sq_le_one (u : ℝ) : |u * Real.exp (-(u ^ 2 / 2))| ≤ 1 := by
  have h1 : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (u ^ 2 / 2)]
  have h2 : |u| ≤ 1 + u ^ 2 / 2 := by
    have hsq : (|u| - 1) ^ 2 ≥ 0 := sq_nonneg _
    have hab : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith only [hsq, hab]
  have h3 : |u| ≤ Real.exp (u ^ 2 / 2) := le_trans h2 h1
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
  have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  calc
    |u| * (Real.exp (u ^ 2 / 2))⁻¹ ≤ Real.exp (u ^ 2 / 2) * (Real.exp (u ^ 2 / 2))⁻¹ :=
      mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hpos.le)
    _ = 1 := mul_inv_cancel₀ hpos.ne'

lemma abs_sq_sub_one_mul_exp_neg_sq_le_one (u : ℝ) :
    |(u ^ 2 - 1) * Real.exp (-(u ^ 2 / 2))| ≤ 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
    Nat.cast_one, div_one, pow_one] at hsum
  have hexp_ge : 1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
    norm_num at hsum ⊢
    linarith
  have hup : u ^ 2 - 1 ≤ Real.exp (u ^ 2 / 2) := by
    nlinarith only [sq_nonneg (u ^ 2 - 2), hexp_ge]
  have hlo : -(u ^ 2 - 1) ≤ Real.exp (u ^ 2 / 2) := by
    nlinarith only [sq_nonneg u, hexp_ge]
  have habs : |u ^ 2 - 1| ≤ Real.exp (u ^ 2 / 2) := abs_le.mpr ⟨by linarith, hup⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
  have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  calc
    |u ^ 2 - 1| * (Real.exp (u ^ 2 / 2))⁻¹ ≤
        Real.exp (u ^ 2 / 2) * (Real.exp (u ^ 2 / 2))⁻¹ :=
      mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr hpos.le)
    _ = 1 := mul_inv_cancel₀ hpos.ne'

lemma exp_sub_one_abs_le {b : ℝ} (hb : |b| ≤ 1 / 2) : |Real.exp b - 1| ≤ 2 * |b| := by
  have hlow : b ≤ Real.exp b - 1 := by linarith [Real.add_one_le_exp b]
  have h1 : 1 - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
  have hb_lt1 : 0 < 1 - b := by
    have := (abs_le.mp hb).2
    linarith
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp b := Real.exp_pos b
  have hup_inv : Real.exp b ≤ (1 - b)⁻¹ := by
    rw [le_inv_comm₀ hpos hb_lt1]
    exact h1
  by_cases hbn : 0 ≤ b
  · have hnonneg : 0 ≤ Real.exp b - 1 := by linarith
    rw [abs_of_nonneg hnonneg, abs_of_nonneg hbn]
    have hge_half : (1 / 2 : ℝ) ≤ 1 - b := by
      have := (abs_le.mp hb).2
      linarith
    have hmul : 1 ≤ (2 * b + 1) * (1 - b) := by nlinarith only [hb, hbn, hge_half]
    have hinv_le : (1 - b)⁻¹ ≤ 2 * b + 1 :=
      (inv_le_iff_one_le_mul₀ hb_lt1).mpr hmul
    linarith
  · have hbn' : b < 0 := lt_of_not_ge hbn
    have hinv_le1 : (1 - b)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      linarith
    have hnonpos : Real.exp b - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos, abs_of_neg hbn']
    linarith

lemma mul_exp_neg_half_le_two {q : ℝ} (_hq : 0 ≤ q) : q * Real.exp (-(q / 2)) ≤ 2 := by
  have h1 : q / 2 ≤ Real.exp (q / 2) := by linarith [Real.add_one_le_exp (q / 2)]
  have hpos : 0 < Real.exp (q / 2) := Real.exp_pos _
  rw [Real.exp_neg]
  calc
    q * (Real.exp (q / 2))⁻¹ = 2 * ((q / 2) * (Real.exp (q / 2))⁻¹) := by ring
    _ ≤ 2 * (Real.exp (q / 2) * (Real.exp (q / 2))⁻¹) := by gcongr
    _ = 2 := by rw [mul_inv_cancel₀ hpos.ne', mul_one]

lemma exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < 1 + u := by linarith
  rw [Real.exp_neg]
  have h2 : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ hpos h1
  have h3 : (1 + u)⁻¹ ≤ 1 - u / 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith only [hu0, hu1]
  linarith

lemma exp_neg_le_div_cube {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 6 / u ^ 3 := by
  have hsum := Real.sum_le_exp_of_nonneg hu.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hsum
  have hge : u ^ 3 / 6 ≤ Real.exp u := by
    have h012 : 0 ≤ u ^ 0 / ↑1 + u ^ 1 / ↑1 + u ^ 2 / ↑2 := by positivity
    norm_num at hsum ⊢
    linarith
  rw [Real.exp_neg]
  have hpow : 0 < u ^ 3 / 6 := by positivity
  have hinv := inv_anti₀ hpow hge
  calc
    (Real.exp u)⁻¹ ≤ (u ^ 3 / 6)⁻¹ := hinv
    _ = 6 / u ^ 3 := by ring

lemma abs_tangProj_le {s : Slab2D} {x : Pt2} {R : ℝ} (hR : 0 ≤ R)
    (hx : distSq x (0, 0) ≤ R ^ 2) : |tangProj s x| ≤ R := by
  unfold tangProj
  have hsq : (-Real.sin s.angle * x.1 + Real.cos s.angle * x.2) ^ 2 ≤ R ^ 2 := by
    have hid := norm_tang_sq s.angle x.1 x.2
    have hx0 : x.1 ^ 2 + x.2 ^ 2 = distSq x (0, 0) := by unfold distSq; ring
    nlinarith only [hid, hx0, hx, sq_nonneg (Real.cos s.angle * x.1 + Real.sin s.angle * x.2)]
  rw [← sq_le_sq₀ (abs_nonneg _) hR, sq_abs]
  exact hsq

lemma normProj_seg (s : Slab2D) (x y : Pt2) (t : ℝ) :
    normProj s ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) =
      normProj s x + t * (Real.cos s.angle * (y.1 - x.1) + Real.sin s.angle * (y.2 - x.2)) := by
  unfold normProj
  ring

lemma tangProj_seg (s : Slab2D) (x y : Pt2) (t : ℝ) :
    tangProj s ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) =
      tangProj s x + t * (-Real.sin s.angle * (y.1 - x.1) + Real.cos s.angle * (y.2 - x.2)) := by
  unfold tangProj
  ring

lemma core_term_val_bound (s : Slab2D) {σ R : ℝ} (hσ1 : 1 ≤ σ) (hσR : 4 * R ≤ σ) (hR : 0 ≤ R)
    {w : Pt2} (hw : distSq w (0, 0) ≤ R ^ 2) :
    |slabTerm s w * (coreFactor s σ w - 1)| ≤ 2 * (R + R ^ 2) / σ := by
  have hσpos : 0 < σ := by linarith
  have hsig2 : σ ≤ σ ^ 2 := by nlinarith only [hσ1]
  have htx : |tangProj s w| ≤ R := abs_tangProj_le hR hw
  have hsq : (tangProj s w) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs (tangProj s w)]
    exact pow_le_pow_left₀ (abs_nonneg _) htx 2
  have hb_bd : |tangProj s w / σ - (tangProj s w) ^ 2 / (2 * σ ^ 2)| ≤ (R + R ^ 2) / σ := by
    have h1 : |tangProj s w / σ| ≤ R / σ := by
      rw [abs_div, abs_of_pos hσpos]
      exact div_le_div_of_nonneg_right htx hσpos.le
    have h2 : |(tangProj s w) ^ 2 / (2 * σ ^ 2)| ≤ R ^ 2 / σ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * σ ^ 2), abs_of_nonneg (sq_nonneg _)]
      rw [div_le_div_iff₀ (by positivity) hσpos]
      nlinarith only [hsq, hσpos, hsig2]
    calc
      |tangProj s w / σ - (tangProj s w) ^ 2 / (2 * σ ^ 2)|
          ≤ |tangProj s w / σ| + |(tangProj s w) ^ 2 / (2 * σ ^ 2)| := abs_sub _ _
      _ ≤ R / σ + R ^ 2 / σ := add_le_add h1 h2
      _ = (R + R ^ 2) / σ := by ring
  have hb_half : |tangProj s w / σ - (tangProj s w) ^ 2 / (2 * σ ^ 2)| ≤ 1 / 2 := by
    have h1 : |tangProj s w / σ| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hσpos, div_le_iff₀ hσpos]
      linarith
    have h2 : |(tangProj s w) ^ 2 / (2 * σ ^ 2)| ≤ 1 / 32 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * σ ^ 2),
        abs_of_nonneg (sq_nonneg _), div_le_iff₀ (by positivity)]
      nlinarith only [hsq, hσR, hR]
    have hab : |tangProj s w / σ - (tangProj s w) ^ 2 / (2 * σ ^ 2)| ≤
        |tangProj s w / σ| + |(tangProj s w) ^ 2 / (2 * σ ^ 2)| := abs_sub _ _
    linarith
  have hk_bd : |coreFactor s σ w - 1| ≤ 2 * (R + R ^ 2) / σ := by
    unfold coreFactor
    have hex := exp_sub_one_abs_le hb_half
    have hex2 : 2 * |tangProj s w / σ - (tangProj s w) ^ 2 / (2 * σ ^ 2)| ≤
        2 * ((R + R ^ 2) / σ) := mul_le_mul_of_nonneg_left hb_bd (by norm_num)
    have hdiv : 2 * ((R + R ^ 2) / σ) = 2 * (R + R ^ 2) / σ := by ring
    linarith
  have hs_bd : |slabTerm s w| ≤ 1 := by
    unfold slabTerm
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith only [sq_nonneg (normProj s w)]
  rw [abs_mul]
  calc
    |slabTerm s w| * |coreFactor s σ w - 1| ≤ 1 * (2 * (R + R ^ 2) / σ) :=
      mul_le_mul hs_bd hk_bd (abs_nonneg _) (by positivity)
    _ = 2 * (R + R ^ 2) / σ := one_mul _

private lemma abs_sum3_bound {a b c A B C T : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C)
    (heq : A + B + C = T) : a + b + c ≤ T := by
  have h1 : |a + b + c| ≤ |a| + |b| + |c| :=
    le_trans (abs_add_le (a + b) c) (add_le_add (abs_add_le a b) le_rfl)
  have h2 : a + b + c ≤ |a + b + c| := le_abs_self _
  linarith

lemma core_term_d2_bound (s : Slab2D) {σ R : ℝ} (hσ1 : 1 ≤ σ) (hσR : 4 * R ≤ σ) (hR : 0 ≤ R)
    {x y : Pt2} (hx : distSq x (0, 0) ≤ R ^ 2) (hy : distSq y (0, 0) ≤ R ^ 2) :
    let h := fun w => slabTerm s w * (coreFactor s σ w - 1)
    ∃ ψ' ψ'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun u => h ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)) (ψ' t) t) ∧
      (∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ ((2 * (R + R ^ 2) + 18) / σ) * distSq x y) := by
  intro h
  have hσpos : 0 < σ := by linarith
  have hσne : σ ≠ 0 := hσpos.ne'
  have hsig2 : σ ≤ σ ^ 2 := by nlinarith only [hσ1]
  let u0 : ℝ := normProj s x
  let du : ℝ := Real.cos s.angle * (y.1 - x.1) + Real.sin s.angle * (y.2 - x.2)
  let v0 : ℝ := tangProj s x
  let dv : ℝ := -Real.sin s.angle * (y.1 - x.1) + Real.cos s.angle * (y.2 - x.2)
  let u : ℝ → ℝ := fun t => u0 + t * du
  let v : ℝ → ℝ := fun t => v0 + t * dv
  let f : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * (u t) ^ 2)
  let f' : ℝ → ℝ := fun t => -(du * u t) * f t
  let f'' : ℝ → ℝ := fun t => du ^ 2 * ((u t) ^ 2 - 1) * f t
  let B : ℝ → ℝ := fun t => v t / σ - (v t) ^ 2 / (2 * σ ^ 2)
  let B' : ℝ → ℝ := fun t => dv * (1 / σ - v t / σ ^ 2)
  let B'' : ℝ → ℝ := fun _ => -(dv ^ 2 / σ ^ 2)
  let eB : ℝ → ℝ := fun t => Real.exp (B t)
  let k : ℝ → ℝ := fun t => eB t - 1
  let k' : ℝ → ℝ := fun t => B' t * eB t
  let k'' : ℝ → ℝ := fun t => (B'' t + (B' t) ^ 2) * eB t
  let ψ' : ℝ → ℝ := fun t => f' t * k t + f t * k' t
  let ψ'' : ℝ → ℝ := fun t => f'' t * k t + 2 * (f' t * k' t) + f t * k'' t
  have hu_deriv : ∀ t : ℝ, HasDerivAt u du t := fun t => by
    simpa [u] using ((hasDerivAt_id t).mul_const du).const_add u0
  have hv_deriv : ∀ t : ℝ, HasDerivAt v dv t := fun t => by
    simpa [v] using ((hasDerivAt_id t).mul_const dv).const_add v0
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
    have he := (((hu_deriv t).pow 2).const_mul (-(1 / 2 : ℝ))).exp
    convert he using 1
    dsimp [f', f]; ring
  have hf'_deriv : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t => by
    have h1 : HasDerivAt (fun z => -(du * u z)) (-(du * du)) t :=
      ((hu_deriv t).const_mul du).neg
    have hp := h1.mul (hf_deriv t)
    convert hp using 1
    dsimp [f'', f']; ring
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t => by
    have h1 := (hv_deriv t).div_const σ
    have h2 := ((hv_deriv t).pow 2).div_const (2 * σ ^ 2)
    convert h1.sub h2 using 1
    dsimp [B']
    field_simp [hσne]
  have hB'_deriv : ∀ t : ℝ, HasDerivAt B' (B'' t) t := fun t => by
    have h2 : HasDerivAt (fun z => 1 / σ - v z / σ ^ 2) (0 - dv / σ ^ 2) t :=
      (hasDerivAt_const t (1 / σ)).sub ((hv_deriv t).div_const (σ ^ 2))
    convert h2.const_mul dv using 1
    dsimp [B'']; ring
  have heB_deriv : ∀ t : ℝ, HasDerivAt eB (k' t) t := fun t => by
    convert (hB_deriv t).exp using 1
    dsimp [k', eB]; ring
  have hk_deriv : ∀ t : ℝ, HasDerivAt k (k' t) t := fun t => (heB_deriv t).sub_const 1
  have hk'_deriv : ∀ t : ℝ, HasDerivAt k' (k'' t) t := fun t => by
    have hp := (hB'_deriv t).mul (heB_deriv t)
    convert hp using 1
    dsimp [k'']; ring
  refine ⟨ψ', ψ'', ?_, ?_, ?_⟩
  · intro t
    have heq : (fun w => h ((1 - w) * x.1 + w * y.1, (1 - w) * x.2 + w * y.2)) =
        fun w => f w * k w := by
      ext w
      dsimp [h, slabTerm, coreFactor, f, k, eB, B, u, v, u0, du, v0, dv]
      rw [normProj_seg s x y w, tangProj_seg s x y w]
    rw [heq]
    exact (hf_deriv t).mul (hk_deriv t)
  · intro t
    have hsum := ((hf'_deriv t).mul (hk_deriv t)).add ((hf_deriv t).mul (hk'_deriv t))
    convert hsum using 1
    dsimp [ψ'']; ring
  · intro t ht
    have hseg_mem : ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) ∈ closedDisk (0, 0) R :=
      seg_mem_closedDisk hx hy ht.1 ht.2
    have hvt_eq : v t = tangProj s ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) := by
      dsimp [v, v0, dv]; rw [tangProj_seg]
    have hvt_bd : |v t| ≤ R := by rw [hvt_eq]; exact abs_tangProj_le hR hseg_mem
    have hvt_sq : (v t) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs (v t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hvt_bd 2
    have hid : du ^ 2 + dv ^ 2 = distSq x y := by
      dsimp [du, dv]; rw [norm_tang_sq]; unfold distSq; ring
    have hdu_sq : du ^ 2 ≤ distSq x y := by nlinarith only [hid, sq_nonneg dv]
    have hdv_sq : dv ^ 2 ≤ distSq x y := by nlinarith only [hid, sq_nonneg du]
    have hdudv : |du| * |dv| ≤ distSq x y := by
      have hsq : (|du| * |dv|) ^ 2 ≤ (distSq x y) ^ 2 := by
        calc
          (|du| * |dv|) ^ 2 = du ^ 2 * dv ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
          _ ≤ distSq x y * distSq x y := mul_le_mul hdu_sq hdv_sq (sq_nonneg _) (distSq_nonneg _ _)
          _ = (distSq x y) ^ 2 := by ring
      nlinarith only [hsq, distSq_nonneg x y, mul_nonneg (abs_nonneg du) (abs_nonneg dv)]
    have hB_half : |B t| ≤ 1 / 2 := by
      have h1 : |v t / σ| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos hσpos, div_le_iff₀ hσpos]
        linarith
      have h2 : |(v t) ^ 2 / (2 * σ ^ 2)| ≤ 1 / 32 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * σ ^ 2),
          abs_of_nonneg (sq_nonneg _), div_le_iff₀ (by positivity)]
        nlinarith only [hvt_sq, hσR, hR]
      have hab : |B t| ≤ |v t / σ| + |(v t) ^ 2 / (2 * σ ^ 2)| := abs_sub _ _
      linarith
    have hB_rad : |B t| ≤ (R + R ^ 2) / σ := by
      have h1 : |v t / σ| ≤ R / σ := by
        rw [abs_div, abs_of_pos hσpos]
        exact div_le_div_of_nonneg_right hvt_bd hσpos.le
      have h2 : |(v t) ^ 2 / (2 * σ ^ 2)| ≤ R ^ 2 / σ := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * σ ^ 2), abs_of_nonneg (sq_nonneg _)]
        rw [div_le_div_iff₀ (by positivity) hσpos]
        nlinarith only [hvt_sq, hσpos, hsig2]
      dsimp [B]
      have hab : |v t / σ - (v t) ^ 2 / (2 * σ ^ 2)| ≤
          |v t / σ| + |(v t) ^ 2 / (2 * σ ^ 2)| := abs_sub _ _
      calc
        |B t| = |v t / σ - (v t) ^ 2 / (2 * σ ^ 2)| := rfl
        _ ≤ |v t / σ| + |(v t) ^ 2 / (2 * σ ^ 2)| := abs_sub _ _
        _ ≤ R / σ + R ^ 2 / σ := add_le_add h1 h2
        _ = (R + R ^ 2) / σ := by ring
    have heB_bd : |eB t| ≤ 2 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact le_trans (Real.exp_le_exp.mpr (abs_le.mp hB_half).2) exp_half_le_two
    have hk_bd : |k t| ≤ 2 * (R + R ^ 2) / σ := by
      have hex := exp_sub_one_abs_le hB_half
      dsimp [k, eB]
      have hex2 : 2 * |B t| ≤ 2 * ((R + R ^ 2) / σ) :=
        mul_le_mul_of_nonneg_left hB_rad (by norm_num)
      have hdiv : 2 * ((R + R ^ 2) / σ) = 2 * (R + R ^ 2) / σ := by ring
      linarith
    have hB'_bd : |B' t| ≤ 2 * |dv| / σ := by
      have hdiv : |v t / σ| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos hσpos, div_le_iff₀ hσpos]
        linarith
      have h1mv : |1 - v t / σ| ≤ 2 := by
        have hab : |1 - v t / σ| ≤ |(1 : ℝ)| + |v t / σ| := abs_sub _ _
        norm_num at hab
        linarith
      have hrew : B' t = (dv / σ) * (1 - v t / σ) := by
        dsimp [B']; field_simp [hσne]
      rw [hrew, abs_mul, abs_div, abs_of_pos hσpos]
      calc
        (|dv| / σ) * |1 - v t / σ| ≤ (|dv| / σ) * 2 :=
          mul_le_mul_of_nonneg_left h1mv (div_nonneg (abs_nonneg _) hσpos.le)
        _ = 2 * |dv| / σ := by ring
    have hk'_bd : |k' t| ≤ 4 * |dv| / σ := by
      dsimp [k']; rw [abs_mul]
      calc
        |B' t| * |eB t| ≤ (2 * |dv| / σ) * 2 :=
          mul_le_mul hB'_bd heB_bd (abs_nonneg _) (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hσpos.le)
        _ = 4 * |dv| / σ := by ring
    have hB''_bd : |B'' t| ≤ distSq x y / σ := by
      dsimp [B'']
      have hsig2pos : 0 < σ ^ 2 := sq_pos_of_pos hσpos
      rw [abs_neg, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hsig2pos]
      rw [div_le_div_iff₀ hsig2pos hσpos]
      nlinarith only [hdv_sq, hσpos, hsig2]
    have hB'sq_bd : |(B' t) ^ 2| ≤ 4 * distSq x y / σ := by
      rw [abs_pow]
      have hsig2pos : 0 < σ ^ 2 := sq_pos_of_pos hσpos
      have hsq : |B' t| ^ 2 ≤ (2 * |dv| / σ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hB'_bd 2
      have h3 : (2 * |dv| / σ) ^ 2 = 4 * dv ^ 2 / σ ^ 2 := by
        rw [div_pow, mul_pow, sq_abs]; ring
      have hdiv : 4 * dv ^ 2 / σ ^ 2 ≤ 4 * distSq x y / σ := by
        rw [div_le_div_iff₀ hsig2pos hσpos]
        nlinarith only [hdv_sq, hσpos, hsig2]
      linarith
    have hk''_bd : |k'' t| ≤ 10 * distSq x y / σ := by
      dsimp [k'']; rw [abs_mul]
      have hsum : |B'' t + (B' t) ^ 2| ≤ 5 * distSq x y / σ := by
        have htriB := abs_add_le (B'' t) ((B' t) ^ 2)
        have h5eq : distSq x y / σ + 4 * distSq x y / σ = 5 * distSq x y / σ := by ring
        linarith [htriB, hB''_bd, hB'sq_bd, h5eq]
      have h5nn : 0 ≤ 5 * distSq x y / σ :=
        div_nonneg (mul_nonneg (by norm_num) (distSq_nonneg x y)) hσpos.le
      calc
        |B'' t + (B' t) ^ 2| * |eB t| ≤ (5 * distSq x y / σ) * 2 :=
          mul_le_mul hsum heB_bd (abs_nonneg _) h5nn
        _ = 10 * distSq x y / σ := by ring
    have hf_bd : |f t| ≤ 1 := by
      dsimp [f]; rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith only [sq_nonneg (u t)]
    have hf'_bd : |f' t| ≤ |du| := by
      dsimp [f', f]
      have hrew : -(du * u t) * Real.exp (-(1 / 2 : ℝ) * (u t) ^ 2) =
          -(du * (u t * Real.exp (-((u t) ^ 2 / 2)))) := by ring_nf
      rw [hrew, abs_neg, abs_mul]
      calc
        |du| * |u t * Real.exp (-((u t) ^ 2 / 2))| ≤ |du| * 1 :=
          mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sq_le_one (u t)) (abs_nonneg du)
        _ = |du| := mul_one _
    have hf''_bd : |f'' t| ≤ distSq x y := by
      dsimp [f'', f]
      have hrew : du ^ 2 * ((u t) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (u t) ^ 2) =
          du ^ 2 * (((u t) ^ 2 - 1) * Real.exp (-((u t) ^ 2 / 2))) := by ring_nf
      rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg du)]
      calc
        du ^ 2 * |((u t) ^ 2 - 1) * Real.exp (-((u t) ^ 2 / 2))| ≤ du ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (abs_sq_sub_one_mul_exp_neg_sq_le_one (u t)) (sq_nonneg du)
        _ = du ^ 2 := mul_one _
        _ ≤ distSq x y := hdu_sq
    have ht1 : |f'' t * k t| ≤ distSq x y * (2 * (R + R ^ 2) / σ) := by
      rw [abs_mul]; exact mul_le_mul hf''_bd hk_bd (abs_nonneg _) (distSq_nonneg _ _)
    have ht2 : |2 * (f' t * k' t)| ≤ (8 / σ) * distSq x y := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      have hmul := mul_le_mul hf'_bd hk'_bd (abs_nonneg _) (abs_nonneg _)
      have h8 : 2 * (|du| * (4 * |dv| / σ)) = (8 / σ) * (|du| * |dv|) := by ring
      have h8b : (8 / σ) * (|du| * |dv|) ≤ (8 / σ) * distSq x y :=
        mul_le_mul_of_nonneg_left hdudv (div_nonneg (by norm_num) hσpos.le)
      linarith
    have ht3 : |f t * k'' t| ≤ 1 * (10 * distSq x y / σ) := by
      rw [abs_mul]; exact mul_le_mul hf_bd hk''_bd (abs_nonneg _) (by norm_num)
    have hrhs : distSq x y * (2 * (R + R ^ 2) / σ) + (8 / σ) * distSq x y +
        1 * (10 * distSq x y / σ) = ((2 * (R + R ^ 2) + 18) / σ) * distSq x y := by ring
    exact abs_sum3_bound ht1 ht2 ht3 hrhs

private lemma cs_quad_2d (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith only [sq_nonneg (a * d - b * c)]

lemma outer_self_bounds (s : Slab2D) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {x y : Pt2} (hx : x ∈ closedDisk (liftedMean s σ) (1 / 2))
    (hy : y ∈ closedDisk (liftedMean s σ) (1 / 2)) :
    let term := fun w => Real.exp (-(quadLifted s σ w))
    (∀ w, distSq w (liftedMean s σ) = (1 / 2 : ℝ) ^ 2 →
      term w ≤ term (liftedMean s σ) - 1 / (16 * σ ^ 2)) ∧
    (∃ ψ' ψ'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun u => term ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)) (ψ' t) t) ∧
      (∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ -(9 / (16 * σ ^ 2)) * distSq x y)) := by
  intro term
  have hσpos : 0 < σ := by linarith
  have hσne : σ ≠ 0 := hσpos.ne'
  have hsig1 : 1 ≤ σ ^ 2 := by nlinarith only [hσ1]
  have hcenter : normProj s (liftedMean s σ) = 0 ∧ tangProj s (liftedMean s σ) - σ = 0 := by
    have hsc : (Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2 = 1 := Real.sin_sq_add_cos_sq s.angle
    unfold normProj tangProj liftedMean
    constructor
    · calc
        Real.cos s.angle * (s.offset * Real.cos s.angle - σ * Real.sin s.angle) +
            Real.sin s.angle * (s.offset * Real.sin s.angle + σ * Real.cos s.angle) - s.offset
            = s.offset * ((Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2) - s.offset := by ring
        _ = 0 := by rw [hsc, mul_one, sub_self]
    · calc
        -Real.sin s.angle * (s.offset * Real.cos s.angle - σ * Real.sin s.angle) +
            Real.cos s.angle * (s.offset * Real.sin s.angle + σ * Real.cos s.angle) - σ
            = σ * ((Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2) - σ := by ring
        _ = 0 := by rw [hsc, mul_one, sub_self]
  have hterm_c : term (liftedMean s σ) = 1 := by
    dsimp [term, quadLifted]
    rw [hcenter.1, hcenter.2]
    norm_num
  have huv_eq : ∀ w : Pt2,
      normProj s w = Real.cos s.angle * (w.1 - (liftedMean s σ).1) +
        Real.sin s.angle * (w.2 - (liftedMean s σ).2) ∧
      tangProj s w - σ = -Real.sin s.angle * (w.1 - (liftedMean s σ).1) +
        Real.cos s.angle * (w.2 - (liftedMean s σ).2) := by
    intro w
    have hsc : (Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2 = 1 := Real.sin_sq_add_cos_sq s.angle
    unfold normProj tangProj liftedMean
    constructor
    · calc
        Real.cos s.angle * w.1 + Real.sin s.angle * w.2 - s.offset
            = Real.cos s.angle * w.1 + Real.sin s.angle * w.2 -
                s.offset * ((Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2) := by rw [hsc, mul_one]
        _ = Real.cos s.angle * (w.1 - (s.offset * Real.cos s.angle - σ * Real.sin s.angle)) +
              Real.sin s.angle * (w.2 - (s.offset * Real.sin s.angle + σ * Real.cos s.angle)) := by ring
    · calc
        -Real.sin s.angle * w.1 + Real.cos s.angle * w.2 - σ
            = -Real.sin s.angle * w.1 + Real.cos s.angle * w.2 -
                σ * ((Real.sin s.angle) ^ 2 + (Real.cos s.angle) ^ 2) := by rw [hsc, mul_one]
        _ = -Real.sin s.angle * (w.1 - (s.offset * Real.cos s.angle - σ * Real.sin s.angle)) +
              Real.cos s.angle * (w.2 - (s.offset * Real.sin s.angle + σ * Real.cos s.angle)) := by ring
  have huv_sq : ∀ w : Pt2,
      (normProj s w) ^ 2 + (tangProj s w - σ) ^ 2 = distSq w (liftedMean s σ) := by
    intro w
    rw [(huv_eq w).1, (huv_eq w).2, norm_tang_sq]
    unfold distSq
    rfl
  constructor
  · intro w hw
    have hsum := huv_sq w
    rw [hw] at hsum
    have hq_ge : 1 / (8 * σ ^ 2) ≤ quadLifted s σ w := by
      unfold quadLifted
      have hnp : (normProj s w) ^ 2 ≤ (normProj s w) ^ 2 * σ ^ 2 := by
        nlinarith only [hsig1, sq_nonneg (normProj s w)]
      rw [div_add_div _ _ (by norm_num) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hsum, hnp, hsig1, sq_nonneg (tangProj s w - σ)]
    have hq_le1 : 1 / (8 * σ ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith only [hsig1]
    have hexp_le : term w ≤ Real.exp (-(1 / (8 * σ ^ 2))) :=
      Real.exp_le_exp.mpr (neg_le_neg hq_ge)
    have hsub := exp_neg_le_one_sub_half (by positivity : 0 ≤ 1 / (8 * σ ^ 2)) hq_le1
    have hhalf : 1 / (8 * σ ^ 2) / 2 = 1 / (16 * σ ^ 2) := by ring
    rw [hterm_c]
    linarith
  · let u0 : ℝ := normProj s x
    let du : ℝ := Real.cos s.angle * (y.1 - x.1) + Real.sin s.angle * (y.2 - x.2)
    let v0 : ℝ := tangProj s x - σ
    let dv : ℝ := -Real.sin s.angle * (y.1 - x.1) + Real.cos s.angle * (y.2 - x.2)
    let u : ℝ → ℝ := fun t => u0 + t * du
    let v : ℝ → ℝ := fun t => v0 + t * dv
    let Q : ℝ → ℝ := fun t => (u t) ^ 2 / 2 + (v t) ^ 2 / (2 * σ ^ 2)
    let Q' : ℝ → ℝ := fun t => u t * du + v t * dv / σ ^ 2
    let Q'' : ℝ := du ^ 2 + dv ^ 2 / σ ^ 2
    let f : ℝ → ℝ := fun t => Real.exp (-(Q t))
    let ψ' : ℝ → ℝ := fun t => -(Q' t) * f t
    let ψ'' : ℝ → ℝ := fun t => (-Q'' + (Q' t) ^ 2) * f t
    have hu_deriv : ∀ t : ℝ, HasDerivAt u du t := fun t => by
      simpa [u] using ((hasDerivAt_id t).mul_const du).const_add u0
    have hv_deriv : ∀ t : ℝ, HasDerivAt v dv t := fun t => by
      simpa [v] using ((hasDerivAt_id t).mul_const dv).const_add v0
    have hQ_deriv : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t => by
      have h1 := ((hu_deriv t).pow 2).div_const (2 : ℝ)
      have h2 := ((hv_deriv t).pow 2).div_const (2 * σ ^ 2)
      convert h1.add h2 using 1
      dsimp [Q']
      field_simp [hσne]
    have hQ'_deriv : ∀ t : ℝ, HasDerivAt Q' Q'' t := fun t => by
      have h1 := (hu_deriv t).mul_const du
      have h2 := ((hv_deriv t).mul_const dv).div_const (σ ^ 2)
      convert h1.add h2 using 1
      dsimp [Q'']; ring
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (ψ' t) t := fun t => by
      convert (hQ_deriv t).neg.exp using 1
      dsimp [ψ', f]; ring
    refine ⟨ψ', ψ'', ?_, ?_, ?_⟩
    · intro t
      have heq : (fun z => term ((1 - z) * x.1 + z * y.1, (1 - z) * x.2 + z * y.2)) = f := by
        ext z
        dsimp [term, quadLifted, f, Q, u, v, u0, du, v0, dv]
        rw [normProj_seg s x y z, tangProj_seg s x y z]
        ring_nf
      rw [heq]
      exact hf_deriv t
    · intro t
      have hp := (hQ'_deriv t).neg.mul (hf_deriv t)
      convert hp using 1
      dsimp [ψ'', ψ']; ring
    · intro t ht
      let segt : Pt2 := ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2)
      have hseg_mem : segt ∈ closedDisk (liftedMean s σ) (1 / 2) :=
        seg_mem_closedDisk hx hy ht.1 ht.2
      have hu_eq : u t = normProj s segt := by
        dsimp [u, u0, du, segt]; rw [normProj_seg]
      have hv_eq : v t = tangProj s segt - σ := by
        dsimp [v, v0, dv, segt]; rw [tangProj_seg]; ring
      have huv_disk : (u t) ^ 2 + (v t) ^ 2 ≤ 1 / 4 := by
        rw [hu_eq, hv_eq, huv_sq]
        have : distSq segt (liftedMean s σ) ≤ (1 / 2 : ℝ) ^ 2 := hseg_mem
        linarith
      have huv_sig : (u t) ^ 2 + (v t) ^ 2 / σ ^ 2 ≤ 1 / 4 := by
        have h1 : (v t) ^ 2 / σ ^ 2 ≤ (v t) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [hsig1, sq_nonneg (v t)]
        linarith
      have hQ_le : Q t ≤ 1 / 4 := by
        dsimp [Q]
        have h1 : (v t) ^ 2 / (2 * σ ^ 2) ≤ (v t) ^ 2 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hsig1, sq_nonneg (v t)]
        linarith
      have hcs : (Q' t) ^ 2 ≤ ((u t) ^ 2 + (v t) ^ 2 / σ ^ 2) * Q'' := by
        have hcs0 := cs_quad_2d (u t) (v t / σ) du (dv / σ)
        have h1 : Q' t = u t * du + (v t / σ) * (dv / σ) := by
          dsimp [Q']; ring
        have h2 : (u t) ^ 2 + (v t / σ) ^ 2 = (u t) ^ 2 + (v t) ^ 2 / σ ^ 2 := by ring
        have h3 : du ^ 2 + (dv / σ) ^ 2 = Q'' := by dsimp [Q'']; ring
        rw [h1, ← h2, ← h3]
        exact hcs0
      have hcs_quarter : (Q' t) ^ 2 ≤ (1 / 4 : ℝ) * Q'' := by
        have hQnn : 0 ≤ Q'' := by dsimp [Q'']; positivity
        exact le_trans hcs (mul_le_mul_of_nonneg_right huv_sig hQnn)
      have hid : du ^ 2 + dv ^ 2 = distSq x y := by
        dsimp [du, dv]; rw [norm_tang_sq]; unfold distSq; ring
      have hQ''_ge : distSq x y / σ ^ 2 ≤ Q'' := by
        dsimp [Q'']
        have hdu_ge : du ^ 2 / σ ^ 2 ≤ du ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [hsig1, sq_nonneg du]
        have heq : distSq x y / σ ^ 2 = du ^ 2 / σ ^ 2 + dv ^ 2 / σ ^ 2 := by
          rw [← hid]; ring
        linarith
      have hf_ge : 3 / 4 ≤ f t := by
        dsimp [f]
        have h1 : 1 - Q t ≤ Real.exp (-(Q t)) := by linarith [Real.add_one_le_exp (-(Q t))]
        linarith
      have hmain : -Q'' + (Q' t) ^ 2 ≤ -(3 / 4 : ℝ) * Q'' := by linarith
      have hmain2 : -Q'' + (Q' t) ^ 2 ≤ -(3 / (4 * σ ^ 2)) * distSq x y := by
        have h34 : -(3 / 4 : ℝ) * Q'' ≤ -(3 / 4 : ℝ) * (distSq x y / σ ^ 2) := by linarith
        linarith [show -(3 / 4 : ℝ) * (distSq x y / σ ^ 2) = -(3 / (4 * σ ^ 2)) * distSq x y by ring]
      have hfnneg : 0 ≤ f t := (Real.exp_pos _).le
      have hneg : -(3 / (4 * σ ^ 2)) * distSq x y ≤ 0 := by
        have : 0 ≤ (3 / (4 * σ ^ 2)) * distSq x y :=
          mul_nonneg (by positivity) (distSq_nonneg x y)
        linarith
      calc
        (-Q'' + (Q' t) ^ 2) * f t ≤ (-(3 / (4 * σ ^ 2)) * distSq x y) * f t :=
          mul_le_mul_of_nonneg_right hmain2 hfnneg
        _ ≤ (-(3 / (4 * σ ^ 2)) * distSq x y) * (3 / 4) := by
          nlinarith only [hf_ge, hneg]
        _ = -(9 / (16 * σ ^ 2)) * distSq x y := by ring

lemma outer_other_bounds (si sj : Slab2D) {σ α : ℝ} (hσ1 : 1 ≤ σ) (_hα : 0 < α)
    (hx0 : ∀ w : Pt2, distSq w (liftedMean si σ) ≤ (1 / 2 : ℝ) ^ 2 → α * σ ^ 2 ≤ quadLifted sj σ w)
    {x y : Pt2} (hx : x ∈ closedDisk (liftedMean si σ) (1 / 2))
    (hy : y ∈ closedDisk (liftedMean si σ) (1 / 2)) :
    let term := fun w => Real.exp (-(quadLifted sj σ w))
    ∃ ψ' ψ'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun u => term ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)) (ψ' t) t) ∧
      (∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ 4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y) := by
  intro term
  have hσpos : 0 < σ := by linarith
  have hσne : σ ≠ 0 := hσpos.ne'
  have hsig1 : 1 ≤ σ ^ 2 := by nlinarith only [hσ1]
  let u0 : ℝ := normProj sj x
  let du : ℝ := Real.cos sj.angle * (y.1 - x.1) + Real.sin sj.angle * (y.2 - x.2)
  let v0 : ℝ := tangProj sj x - σ
  let dv : ℝ := -Real.sin sj.angle * (y.1 - x.1) + Real.cos sj.angle * (y.2 - x.2)
  let u : ℝ → ℝ := fun t => u0 + t * du
  let v : ℝ → ℝ := fun t => v0 + t * dv
  let Q : ℝ → ℝ := fun t => (u t) ^ 2 / 2 + (v t) ^ 2 / (2 * σ ^ 2)
  let Q' : ℝ → ℝ := fun t => u t * du + v t * dv / σ ^ 2
  let Q'' : ℝ := du ^ 2 + dv ^ 2 / σ ^ 2
  let f : ℝ → ℝ := fun t => Real.exp (-(Q t))
  let ψ' : ℝ → ℝ := fun t => -(Q' t) * f t
  let ψ'' : ℝ → ℝ := fun t => (-Q'' + (Q' t) ^ 2) * f t
  have hu_deriv : ∀ t : ℝ, HasDerivAt u du t := fun t => by
    simpa [u] using ((hasDerivAt_id t).mul_const du).const_add u0
  have hv_deriv : ∀ t : ℝ, HasDerivAt v dv t := fun t => by
    simpa [v] using ((hasDerivAt_id t).mul_const dv).const_add v0
  have hQ_deriv : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t => by
    have h1 := ((hu_deriv t).pow 2).div_const (2 : ℝ)
    have h2 := ((hv_deriv t).pow 2).div_const (2 * σ ^ 2)
    convert h1.add h2 using 1
    dsimp [Q']
    field_simp [hσne]
  have hQ'_deriv : ∀ t : ℝ, HasDerivAt Q' Q'' t := fun t => by
    have h1 := (hu_deriv t).mul_const du
    have h2 := ((hv_deriv t).mul_const dv).div_const (σ ^ 2)
    convert h1.add h2 using 1
    dsimp [Q'']; ring
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (ψ' t) t := fun t => by
    convert (hQ_deriv t).neg.exp using 1
    dsimp [ψ', f]; ring
  refine ⟨ψ', ψ'', ?_, ?_, ?_⟩
  · intro t
    have heq : (fun z => term ((1 - z) * x.1 + z * y.1, (1 - z) * x.2 + z * y.2)) = f := by
      ext z
      dsimp [term, quadLifted, f, Q, u, v, u0, du, v0, dv]
      rw [normProj_seg sj x y z, tangProj_seg sj x y z]
      ring_nf
    rw [heq]
    exact hf_deriv t
  · intro t
    have hp := (hQ'_deriv t).neg.mul (hf_deriv t)
    convert hp using 1
    dsimp [ψ'', ψ']; ring
  · intro t ht
    let segt : Pt2 := ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2)
    have hseg_mem : segt ∈ closedDisk (liftedMean si σ) (1 / 2) :=
      seg_mem_closedDisk hx hy ht.1 ht.2
    have hQ_eq : Q t = quadLifted sj σ segt := by
      dsimp [Q, u, v, u0, du, v0, dv, segt, quadLifted]
      rw [normProj_seg sj x y t, tangProj_seg sj x y t]
      ring_nf
    have hQ_ge : α * σ ^ 2 ≤ Q t := by rw [hQ_eq]; exact hx0 segt hseg_mem
    have hQ_nn : 0 ≤ Q t := by dsimp [Q]; positivity
    have hid : du ^ 2 + dv ^ 2 = distSq x y := by
      dsimp [du, dv]; rw [norm_tang_sq]; unfold distSq; ring
    have hdv_le : dv ^ 2 / σ ^ 2 ≤ dv ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hsig1, sq_nonneg dv]
    have hQ''_le : Q'' ≤ distSq x y := by
      dsimp [Q'']; linarith
    have hcs : (Q' t) ^ 2 ≤ 2 * Q t * Q'' := by
      have hcs0 := cs_quad_2d (u t) (v t / σ) du (dv / σ)
      have h1 : Q' t = u t * du + (v t / σ) * (dv / σ) := by
        dsimp [Q']; ring
      have h2 : (u t) ^ 2 + (v t / σ) ^ 2 = 2 * Q t := by
        dsimp [Q]; ring
      have h3 : du ^ 2 + (dv / σ) ^ 2 = Q'' := by dsimp [Q'']; ring
      rw [h1, ← h2, ← h3]
      exact hcs0
    have hQ'sq_le : (Q' t) ^ 2 ≤ 2 * Q t * distSq x y :=
      le_trans hcs (mul_le_mul_of_nonneg_left hQ''_le (by positivity))
    have hf_eq : f t = Real.exp (-(Q t / 2)) * Real.exp (-(Q t / 2)) := by
      dsimp [f]; rw [← Real.exp_add]; congr 1; ring
    have h2exp : Real.exp (-(Q t / 2)) ≤ Real.exp (-((α / 2) * σ ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hQ''_nn : 0 ≤ Q'' := by dsimp [Q'']; positivity
    have hstep1 : 2 * (Q t * Real.exp (-(Q t / 2))) ≤ 2 * 2 :=
      mul_le_mul_of_nonneg_left (mul_exp_neg_half_le_two hQ_nn) (by norm_num)
    have hstep2 : 2 * (Q t * Real.exp (-(Q t / 2))) * Real.exp (-(Q t / 2)) ≤
        2 * 2 * Real.exp (-((α / 2) * σ ^ 2)) :=
      mul_le_mul hstep1 h2exp (Real.exp_pos _).le (by norm_num)
    calc
      (-Q'' + (Q' t) ^ 2) * f t ≤ (Q' t) ^ 2 * f t :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ (2 * Q t * distSq x y) * f t :=
        mul_le_mul_of_nonneg_right hQ'sq_le (Real.exp_pos _).le
      _ = 2 * (Q t * Real.exp (-(Q t / 2))) * Real.exp (-(Q t / 2)) * distSq x y := by
        rw [hf_eq]; ring
      _ ≤ 2 * 2 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y :=
        mul_le_mul_of_nonneg_right hstep2 (distSq_nonneg x y)
      _ = 4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y := by ring

private lemma outer_other_quad_ge (si sj : Slab2D) {σ s_min d_max : ℝ}
    (hσpos : 0 < σ) (hs_pos : 0 < s_min)
    (hsin : s_min ≤ |Real.sin (sj.angle - si.angle)|)
    (hdi : |si.offset| ≤ d_max) (hdj : |sj.offset| ≤ d_max)
    (hCoff_le : (2 * d_max + 1) ≤ s_min * σ / 2)
    {w : Pt2} (hw : distSq w (liftedMean si σ) ≤ (1 / 2 : ℝ) ^ 2) :
    (s_min ^ 2 / 8) * σ ^ 2 ≤ quadLifted sj σ w := by
  have hproj : normProj sj w =
      normProj sj (liftedMean si σ) +
        (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
         Real.sin sj.angle * (w.2 - (liftedMean si σ).2)) := by
    unfold normProj; ring
  have hd_diff_sq : (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
      Real.sin sj.angle * (w.2 - (liftedMean si σ).2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have := norm_tang_sq sj.angle (w.1 - (liftedMean si σ).1) (w.2 - (liftedMean si σ).2)
    unfold distSq at hw
    nlinarith only [this, hw, sq_nonneg (-Real.sin sj.angle * (w.1 - (liftedMean si σ).1) +
      Real.cos sj.angle * (w.2 - (liftedMean si σ).2))]
  have hd_diff : |Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
      Real.sin sj.angle * (w.2 - (liftedMean si σ).2)| ≤ 1 / 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    exact hd_diff_sq
  have hcenter_eq : normProj sj (liftedMean si σ) =
      si.offset * (Real.cos sj.angle * Real.cos si.angle +
        Real.sin sj.angle * Real.sin si.angle) - sj.offset +
      σ * Real.sin (sj.angle - si.angle) := by
    unfold normProj liftedMean
    rw [Real.sin_sub]
    ring
  have hcos_sin_bd : |Real.cos sj.angle * Real.cos si.angle +
      Real.sin sj.angle * Real.sin si.angle| ≤ 1 := by
    rw [← Real.cos_sub]
    exact Real.abs_cos_le_one _
  have hrem_bd : |si.offset * (Real.cos sj.angle * Real.cos si.angle +
      Real.sin sj.angle * Real.sin si.angle) - sj.offset +
      (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
       Real.sin sj.angle * (w.2 - (liftedMean si σ).2))| ≤ 2 * d_max + 1 := by
    have h1 : |si.offset * (Real.cos sj.angle * Real.cos si.angle +
        Real.sin sj.angle * Real.sin si.angle)| ≤ |si.offset| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hcos_sin_bd
    have h2 : |si.offset * (Real.cos sj.angle * Real.cos si.angle +
        Real.sin sj.angle * Real.sin si.angle) - sj.offset| ≤ |si.offset| + |sj.offset| :=
      le_trans (abs_sub _ _) (add_le_add h1 le_rfl)
    have h3 := abs_add_le (si.offset * (Real.cos sj.angle * Real.cos si.angle +
      Real.sin sj.angle * Real.sin si.angle) - sj.offset)
      (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
       Real.sin sj.angle * (w.2 - (liftedMean si σ).2))
    linarith
  have hsin_ge : s_min * σ ≤ |σ * Real.sin (sj.angle - si.angle)| := by
    rw [abs_mul, abs_of_pos hσpos]
    nlinarith only [hsin, hσpos]
  have hu_abs : s_min * σ / 2 ≤ |normProj sj w| := by
    rw [hproj, hcenter_eq]
    have hrew : si.offset * (Real.cos sj.angle * Real.cos si.angle +
        Real.sin sj.angle * Real.sin si.angle) - sj.offset +
        σ * Real.sin (sj.angle - si.angle) +
        (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
         Real.sin sj.angle * (w.2 - (liftedMean si σ).2)) =
        σ * Real.sin (sj.angle - si.angle) +
        (si.offset * (Real.cos sj.angle * Real.cos si.angle +
        Real.sin sj.angle * Real.sin si.angle) - sj.offset +
        (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
         Real.sin sj.angle * (w.2 - (liftedMean si σ).2))) := by ring
    rw [hrew]
    have htri := abs_sub_abs_le_abs_add (σ * Real.sin (sj.angle - si.angle))
      (si.offset * (Real.cos sj.angle * Real.cos si.angle +
      Real.sin sj.angle * Real.sin si.angle) - sj.offset +
      (Real.cos sj.angle * (w.1 - (liftedMean si σ).1) +
       Real.sin sj.angle * (w.2 - (liftedMean si σ).2)))
    linarith
  have hu_sq : (s_min * σ / 2) ^ 2 ≤ (normProj sj w) ^ 2 := by
    rw [← sq_abs (normProj sj w)]
    exact pow_le_pow_left₀ (by positivity) hu_abs 2
  unfold quadLifted
  have heq : (s_min ^ 2 / 8) * σ ^ 2 = (s_min * σ / 2) ^ 2 / 2 := by ring
  rw [heq]
  have hdn : 0 ≤ (tangProj sj w - σ) ^ 2 / (2 * σ ^ 2) := by positivity
  linarith

private lemma core_disk_strong_concave {k : ℕ} (S : Fin k → Slab2D) {p : Pt2} {r c R σ : ℝ}
    (hσ1 : 1 ≤ σ) (hσR : 4 * R ≤ σ) (hR : 0 ≤ R)
    (hcore_in_R : ∀ x ∈ closedDisk p r, distSq x (0, 0) ≤ R ^ 2)
    (hconc : IsStronglyConcaveOn (slabDensity S) (closedDisk p r) c)
    (hσ_d2 : (k : ℝ) * (2 * (R + R ^ 2) + 18) / σ < c) :
    IsStronglyConcaveOn (rawSum S σ) (closedDisk p r)
      (Real.exp (-(1 / 2 : ℝ)) * (c - (k : ℝ) * (2 * (R + R ^ 2) + 18) / σ)) := by
  have hσpos : 0 < σ := by linarith
  let pert : Pt2 → ℝ := fun x => ∑ i : Fin k, slabTerm (S i) x * (coreFactor (S i) σ x - 1)
  have hraw_eq : rawSum S σ = fun x => Real.exp (-(1 / 2 : ℝ)) * (slabDensity S x + pert x) := by
    ext x
    rw [rawSum_eq_exp_core S σ hσpos.ne']
    congr 1
    dsimp [slabDensity, slabTerm, normProj, pert]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hraw_eq]
  have hbase : IsStronglyConcaveOn (fun x => slabDensity S x + pert x) (closedDisk p r)
      (c - (k : ℝ) * (2 * (R + R ^ 2) + 18) / σ) := by
    refine strongly_concave_add_of_deriv2_bound hconc hσ_d2 ?_
    intro x hx y hy
    have hxR := hcore_in_R x hx
    have hyR := hcore_in_R y hy
    have hterms : ∀ i : Fin k, ∃ ψ' ψ'' : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt (fun u => slabTerm (S i) ((1 - u) * x.1 + u * y.1,
          (1 - u) * x.2 + u * y.2) * (coreFactor (S i) σ ((1 - u) * x.1 + u * y.1,
          (1 - u) * x.2 + u * y.2) - 1)) (ψ' t) t) ∧
        (∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ ((2 * (R + R ^ 2) + 18) / σ) * distSq x y) :=
      fun i => core_term_d2_bound (S i) hσ1 hσR hR hxR hyR
    choose ψ' ψ'' h1 h2 hle using hterms
    refine ⟨fun t => ∑ i : Fin k, ψ' i t, fun t => ∑ i : Fin k, ψ'' i t, ?_, ?_, ?_⟩
    · intro t _
      have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin k))) (fun i _ => h1 i t)
      convert hs using 1
      ext u
      simp only [Finset.sum_apply, pert]
    · intro t _
      have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin k))) (fun i _ => h2 i t)
      convert hs using 1
      ext u
      simp only [Finset.sum_apply]
    · intro t ht
      calc
        ∑ i : Fin k, ψ'' i t ≤ ∑ _i : Fin k, ((2 * (R + R ^ 2) + 18) / σ) * distSq x y :=
          Finset.sum_le_sum fun i _ => hle i t ht
        _ = ((k : ℝ) * (2 * (R + R ^ 2) + 18) / σ) * distSq x y := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  refine ⟨mul_pos (Real.exp_pos _) hbase.1, fun x hx y hy t ht0 ht1 => ?_⟩
  have hsc := hbase.2 x hx y hy t ht0 ht1
  have hepos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  nlinarith only [hsc, hepos]

private lemma core_disk_bdy_lt {k : ℕ} (S : Fin k → Slab2D) {p y : Pt2} {R δ σ : ℝ}
    (hσ1 : 1 ≤ σ) (hσR : 4 * R ≤ σ) (hR : 0 ≤ R)
    (hyR : distSq y (0, 0) ≤ R ^ 2) (hpR : distSq p (0, 0) ≤ R ^ 2)
    (hgap : slabDensity S y ≤ slabDensity S p - δ)
    (hσ_val : (k : ℝ) * (2 * (R + R ^ 2)) / σ < δ / 2) :
    rawSum S σ y < rawSum S σ p := by
  have hσpos : 0 < σ := by linarith
  let pert : Pt2 → ℝ := fun w => ∑ i : Fin k, slabTerm (S i) w * (coreFactor (S i) σ w - 1)
  have hraw_eq : rawSum S σ = fun w => Real.exp (-(1 / 2 : ℝ)) * (slabDensity S w + pert w) := by
    ext w
    rw [rawSum_eq_exp_core S σ hσpos.ne']
    congr 1
    dsimp [slabDensity, slabTerm, normProj, pert]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpy : |pert y| ≤ (k : ℝ) * (2 * (R + R ^ 2)) / σ := by
    calc
      |pert y| ≤ ∑ i : Fin k, |slabTerm (S i) y * (coreFactor (S i) σ y - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (2 * (R + R ^ 2) / σ) :=
        Finset.sum_le_sum fun i _ => core_term_val_bound (S i) hσ1 hσR hR hyR
      _ = (k : ℝ) * (2 * (R + R ^ 2)) / σ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hpp : |pert p| ≤ (k : ℝ) * (2 * (R + R ^ 2)) / σ := by
    calc
      |pert p| ≤ ∑ i : Fin k, |slabTerm (S i) p * (coreFactor (S i) σ p - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (2 * (R + R ^ 2) / σ) :=
        Finset.sum_le_sum fun i _ => core_term_val_bound (S i) hσ1 hσR hR hpR
      _ = (k : ℝ) * (2 * (R + R ^ 2)) / σ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hpy_up : pert y < δ / 2 := by linarith [(abs_le.mp hpy).2]
  have hpp_lo : -(δ / 2) < pert p := by linarith [(abs_le.mp hpp).1]
  rw [hraw_eq]
  exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)

private lemma outer_disk_strong_concave {k : ℕ} (S : Fin k → Slab2D) (i0 : Fin k)
    {σ s_min d_max : ℝ} (hσ1 : 1 ≤ σ) (hs_pos : 0 < s_min)
    (hsin : ∀ j, j ≠ i0 → s_min ≤ |Real.sin ((S j).angle - (S i0).angle)|)
    (hd_le : ∀ i, |(S i).offset| ≤ d_max)
    (hCoff_le : 2 * d_max + 1 ≤ s_min * σ / 2)
    (hB1 : 384 * (k : ℝ) / (s_min ^ 2 / 16) ^ 3 < σ) :
    IsStronglyConcaveOn (rawSum S σ) (closedDisk (liftedMean (S i0) σ) (1 / 2))
      (1 / (4 * σ ^ 2)) := by
  classical
  have hσpos : 0 < σ := by linarith
  let α : ℝ := s_min ^ 2 / 8
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let selfFn : Pt2 → ℝ := fun w => Real.exp (-(quadLifted (S i0) σ w))
  let otherFn : Pt2 → ℝ := fun w =>
    ∑ j ∈ Finset.univ.erase i0, Real.exp (-(quadLifted (S j) σ w))
  have hsplit : rawSum S σ = fun w => selfFn w + otherFn w := by
    ext w
    dsimp [rawSum, selfFn, otherFn]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  have hother_q : ∀ j : Fin k, j ≠ i0 → ∀ w : Pt2,
      distSq w (liftedMean (S i0) σ) ≤ (1 / 2 : ℝ) ^ 2 → α * σ ^ 2 ≤ quadLifted (S j) σ w :=
    fun j hji _ hw => outer_other_quad_ge (S i0) (S j) hσpos hs_pos (hsin j hji)
      (hd_le i0) (hd_le j) hCoff_le hw
  have hself_conc : IsStronglyConcaveOn selfFn (closedDisk (liftedMean (S i0) σ) (1 / 2))
      (9 / (16 * σ ^ 2)) := by
    refine ⟨by positivity, fun x hx y hy t ht0 ht1 => ?_⟩
    obtain ⟨ψ', ψ'', h1, h2, hle⟩ := (outer_self_bounds (S i0) hσ1 hx hy).2
    have hle' : ∀ u ∈ Set.Icc (0 : ℝ) 1, ψ'' u ≤ -((9 / (16 * σ ^ 2)) * distSq x y) :=
      fun u hu => by linarith [hle u hu]
    have hK := strongly_concave_of_deriv2_le (fun u _ => h1 u) (fun u _ => h2 u) hle' t ht0 ht1
    have hseg0 : ((1 - (0 : ℝ)) * x.1 + (0 : ℝ) * y.1, (1 - (0 : ℝ)) * x.2 + (0 : ℝ) * y.2) = x := by
      ext <;> ring
    have hseg1 : ((1 - (1 : ℝ)) * x.1 + (1 : ℝ) * y.1, (1 - (1 : ℝ)) * x.2 + (1 : ℝ) * y.2) = y := by
      ext <;> ring
    dsimp [selfFn] at hK ⊢
    rw [hseg0, hseg1] at hK
    linarith [hK, show (9 / (16 * σ ^ 2) * distSq x y) / 2 * t * (1 - t) =
      (9 / (16 * σ ^ 2)) / 2 * t * (1 - t) * distSq x y by ring]
  have hexp_bd : Real.exp (-((α / 2) * σ ^ 2)) ≤ 6 / ((α / 2) * σ ^ 2) ^ 3 :=
    exp_neg_le_div_cube (by positivity)
  have hmul : 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2)) ≤
      24 * (k : ℝ) / ((α / 2) ^ 3 * σ ^ 6) := by
    calc
      4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))
          ≤ 4 * (k : ℝ) * (6 / ((α / 2) * σ ^ 2) ^ 3) := by gcongr
      _ = 24 * (k : ℝ) / ((α / 2) ^ 3 * σ ^ 6) := by ring
  have ha2 : α / 2 = s_min ^ 2 / 16 := by dsimp [α]; ring
  have hle516 : 24 * (k : ℝ) / ((α / 2) ^ 3 * σ ^ 6) ≤ 5 / (16 * σ ^ 2) := by
    rw [ha2]
    have h1 : 384 * (k : ℝ) ≤ (s_min ^ 2 / 16) ^ 3 * σ := by
      have hlt := ((div_lt_iff₀ (by positivity : 0 < (s_min ^ 2 / 16) ^ 3)).mp hB1).le
      linarith [show σ * (s_min ^ 2 / 16) ^ 3 = (s_min ^ 2 / 16) ^ 3 * σ by ring]
    have hsig36 : σ ^ 3 ≤ σ ^ 6 := by
      have hsig2 : 1 ≤ σ ^ 2 := by nlinarith only [hσ1]
      have hsig3 : 1 ≤ σ ^ 3 := by nlinarith only [hσ1, hsig2]
      nlinarith only [hσpos, hsig3]
    have ha_pos : 0 < (s_min ^ 2 / 16) ^ 3 := by positivity
    have hpol : 384 * (k : ℝ) * σ ^ 2 ≤ ((s_min ^ 2 / 16) ^ 3 * σ) * σ ^ 2 := by
      nlinarith only [h1, sq_nonneg σ]
    have hpol2 : 24 * (k : ℝ) * (16 * σ ^ 2) ≤ 5 * ((s_min ^ 2 / 16) ^ 3 * σ ^ 6) := by
      have hsig_eq : ((s_min ^ 2 / 16) ^ 3 * σ) * σ ^ 2 = (s_min ^ 2 / 16) ^ 3 * σ ^ 3 := by ring
      have hle_big : (s_min ^ 2 / 16) ^ 3 * σ ^ 3 ≤ (s_min ^ 2 / 16) ^ 3 * σ ^ 6 := by
        nlinarith only [ha_pos, hsig36]
      have h24 : 24 * (k : ℝ) * (16 * σ ^ 2) = 384 * (k : ℝ) * σ ^ 2 := by ring
      have h5x : (s_min ^ 2 / 16) ^ 3 * σ ^ 6 ≤ 5 * ((s_min ^ 2 / 16) ^ 3 * σ ^ 6) := by
        have hpos6 : 0 ≤ (s_min ^ 2 / 16) ^ 3 * σ ^ 6 := mul_nonneg ha_pos.le (pow_nonneg hσpos.le 6)
        linarith
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact hpol2
  have hlt916 : 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2)) < 9 / (16 * σ ^ 2) := by
    have h5lt9 : 5 / (16 * σ ^ 2) < 9 / (16 * σ ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [sq_pos_of_pos hσpos]
    linarith
  have hother_conc : IsStronglyConcaveOn (fun w => selfFn w + otherFn w)
      (closedDisk (liftedMean (S i0) σ) (1 / 2))
      (9 / (16 * σ ^ 2) - 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))) := by
    refine strongly_concave_add_of_deriv2_bound hself_conc hlt916 ?_
    intro x hx y hy
    have hterms : ∀ j : Fin k, j ≠ i0 → ∃ ψ' ψ'' : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt (fun u => Real.exp (-(quadLifted (S j) σ
          ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)))) (ψ' t) t) ∧
        (∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ 4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y) :=
      fun j hji => outer_other_bounds (S i0) (S j) hσ1 hα_pos (hother_q j hji) hx hy
    let ψ'_sub : Fin k → ℝ → ℝ := fun j =>
      if h : j = i0 then fun _ => 0 else Classical.choose (hterms j h)
    let ψ''_sub : Fin k → ℝ → ℝ := fun j =>
      if h : j = i0 then fun _ => 0 else Classical.choose (Classical.choose_spec (hterms j h))
    refine ⟨fun t => ∑ j ∈ Finset.univ.erase i0, ψ'_sub j t,
      fun t => ∑ j ∈ Finset.univ.erase i0, ψ''_sub j t, ?_, ?_, ?_⟩
    · intro t _
      have hsub1 : ∀ j ∈ Finset.univ.erase i0,
          HasDerivAt (fun u => Real.exp (-(quadLifted (S j) σ
            ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)))) (ψ'_sub j t) t := by
        intro j hj
        have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
        dsimp [ψ'_sub]
        simp only [hne, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (hterms j hne))).1 t
      have hs := HasDerivAt.sum hsub1
      convert hs using 1
      ext u
      simp only [Finset.sum_apply, otherFn]
    · intro t _
      have hsub2 : ∀ j ∈ Finset.univ.erase i0, HasDerivAt (ψ'_sub j) (ψ''_sub j t) t := by
        intro j hj
        have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
        dsimp [ψ'_sub, ψ''_sub]
        simp only [hne, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (hterms j hne))).2.1 t
      have hs := HasDerivAt.sum hsub2
      convert hs using 1
      ext u
      simp only [Finset.sum_apply]
    · intro t ht
      calc
        ∑ j ∈ Finset.univ.erase i0, ψ''_sub j t
            ≤ ∑ _j ∈ Finset.univ.erase i0,
                (4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
              dsimp [ψ''_sub]
              simp only [hne, ↓reduceDIte]
              exact (Classical.choose_spec (Classical.choose_spec (hterms j hne))).2.2 t ht
        _ = ((Finset.univ.erase i0).card : ℝ) *
              (4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * (4 * Real.exp (-((α / 2) * σ ^ 2)) * distSq x y) := by
            have hcard : ((Finset.univ.erase i0).card : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i0)).trans_eq (Fintype.card_fin k)
            gcongr
            exact mul_nonneg (by positivity) (distSq_nonneg x y)
        _ = (4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))) * distSq x y := by ring
  rw [hsplit]
  refine ⟨by positivity, fun x hx y hy t ht0 ht1 => ?_⟩
  have hsc := hother_conc.2 x hx y hy t ht0 ht1
  have hge_quart : 1 / (4 * σ ^ 2) ≤ 9 / (16 * σ ^ 2) - 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2)) := by
    have h416 : 1 / (4 * σ ^ 2) = 4 / (16 * σ ^ 2) := by ring
    have h945 : 9 / (16 * σ ^ 2) - 5 / (16 * σ ^ 2) = 4 / (16 * σ ^ 2) := by ring
    linarith
  have hcoef : 0 ≤ (1 / 2 : ℝ) * t * (1 - t) * distSq x y :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) (sub_nonneg.mpr ht1)) (distSq_nonneg x y)
  have hmul_le : (1 / (4 * σ ^ 2) / 2) * t * (1 - t) * distSq x y ≤
      ((9 / (16 * σ ^ 2) - 4 * (k : ℝ) * Real.exp (-((α / 2) * σ ^ 2))) / 2) * t * (1 - t) * distSq x y := by
    nlinarith only [hge_quart, hcoef]
  linarith

private lemma outer_disk_bdy_lt {k : ℕ} (hk : 0 < k) (S : Fin k → Slab2D) (i0 : Fin k)
    {σ s_min d_max : ℝ} (hσ1 : 1 ≤ σ) (hs_pos : 0 < s_min)
    (hsin : ∀ j, j ≠ i0 → s_min ≤ |Real.sin ((S j).angle - (S i0).angle)|)
    (hd_le : ∀ i, |(S i).offset| ≤ d_max)
    (hCoff_le : 2 * d_max + 1 ≤ s_min * σ / 2)
    (hB2 : 768 * (k : ℝ) / (s_min ^ 2 / 8) ^ 3 < σ)
    {y : Pt2} (hy : distSq y (liftedMean (S i0) σ) = (1 / 2 : ℝ) ^ 2) :
    rawSum S σ y < rawSum S σ (liftedMean (S i0) σ) := by
  have hσpos : 0 < σ := by linarith
  let α : ℝ := s_min ^ 2 / 8
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let selfFn : Pt2 → ℝ := fun w => Real.exp (-(quadLifted (S i0) σ w))
  let otherFn : Pt2 → ℝ := fun w =>
    ∑ j ∈ Finset.univ.erase i0, Real.exp (-(quadLifted (S j) σ w))
  have hsplit : rawSum S σ = fun w => selfFn w + otherFn w := by
    ext w
    dsimp [rawSum, selfFn, otherFn]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  have hc_mem : liftedMean (S i0) σ ∈ closedDisk (liftedMean (S i0) σ) (1 / 2) :=
    center_mem_closedDisk _ _
  have hy_mem : y ∈ closedDisk (liftedMean (S i0) σ) (1 / 2) := le_of_eq hy
  have hself_drop := (outer_self_bounds (S i0) hσ1 hc_mem hc_mem).1 y hy
  have hother_pos : 0 ≤ otherFn (liftedMean (S i0) σ) :=
    Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have hother_up : otherFn y ≤ (k : ℝ) * Real.exp (-(α * σ ^ 2)) := by
    calc
      otherFn y ≤ ∑ _j ∈ Finset.univ.erase i0, Real.exp (-(α * σ ^ 2)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hne := (Finset.mem_erase.mp hj).1
        exact Real.exp_le_exp.mpr (neg_le_neg
          (outer_other_quad_ge (S i0) (S j) hσpos hs_pos (hsin j hne) (hd_le i0) (hd_le j) hCoff_le hy_mem))
      _ = ((Finset.univ.erase i0).card : ℝ) * Real.exp (-(α * σ ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * Real.exp (-(α * σ ^ 2)) := by
        have hcard : ((Finset.univ.erase i0).card : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i0)).trans_eq (Fintype.card_fin k)
        gcongr
  have hother_small : (k : ℝ) * Real.exp (-(α * σ ^ 2)) < 1 / (16 * σ ^ 2) := by
    have hexp_bd : Real.exp (-(α * σ ^ 2)) ≤ 6 / (α * σ ^ 2) ^ 3 :=
      exp_neg_le_div_cube (by positivity)
    have ha_eq : α = s_min ^ 2 / 8 := rfl
    have h1 : 768 * (k : ℝ) < α ^ 3 * σ := by
      rw [ha_eq]
      have hlt := (div_lt_iff₀ (by positivity : 0 < (s_min ^ 2 / 8) ^ 3)).mp hB2
      linarith [show σ * (s_min ^ 2 / 8) ^ 3 = (s_min ^ 2 / 8) ^ 3 * σ by ring]
    have hlt : 6 * (k : ℝ) / (α ^ 3 * σ ^ 6) < 1 / (16 * σ ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hsig2 : 1 ≤ σ ^ 2 := by nlinarith only [hσ1]
      have hsig3 : 1 ≤ σ ^ 3 := by nlinarith only [hσ1, hsig2]
      have hsig36 : σ ^ 3 ≤ σ ^ 6 := by nlinarith only [hσpos, hsig3]
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have ha3 : 0 < α ^ 3 := by positivity
      have h96 : 96 * (k : ℝ) < α ^ 3 * σ := by nlinarith only [h1, hkpos, hσpos]
      have h96_3 : 96 * (k : ℝ) * σ ^ 2 < α ^ 3 * σ ^ 3 := by
        nlinarith only [h96, sq_pos_of_pos hσpos]
      have h96_6 : 96 * (k : ℝ) * σ ^ 2 < α ^ 3 * σ ^ 6 := by
        nlinarith only [h96_3, ha3, hsig36]
      linarith
    calc
      (k : ℝ) * Real.exp (-(α * σ ^ 2)) ≤ (k : ℝ) * (6 / (α * σ ^ 2) ^ 3) := by gcongr
      _ = 6 * (k : ℝ) / (α ^ 3 * σ ^ 6) := by ring
      _ < 1 / (16 * σ ^ 2) := hlt
  rw [hsplit]
  linarith

private lemma core_outer_disj_aux {p q : Pt2} {r R σ : ℝ}
    (hr : 0 < r) (hpR : Real.sqrt (distSq p (0, 0)) + r ≤ R)
    (hmu : σ ≤ Real.sqrt (distSq q (0, 0))) (hsep : 2 * R + 2 ≤ σ) :
    (r + 1 / 2) ^ 2 < distSq p q := by
  have htri := distSq_triangle q p (0, 0)
  have h0 : 0 ≤ Real.sqrt (distSq p (0, 0)) := Real.sqrt_nonneg _
  have hdiff : r + 1 / 2 < Real.sqrt (distSq q p) := by linarith
  rw [distSq_comm] at hdiff
  have hsq : Real.sqrt (distSq p q) ^ 2 = distSq p q := Real.sq_sqrt (distSq_nonneg _ _)
  have hnn := Real.sqrt_nonneg (distSq p q)
  nlinarith only [hdiff, hsq, hnn, hr]

private lemma outer_outer_disj_aux {p q : Pt2}
    (hp : 1 < Real.sqrt (distSq p q)) :
    (1 / 2 + 1 / 2 : ℝ) ^ 2 < distSq p q := by
  have hsq : Real.sqrt (distSq p q) ^ 2 = distSq p q := Real.sq_sqrt (distSq_nonneg _ _)
  have hnn := Real.sqrt_nonneg (distSq p q)
  nlinarith only [hp, hsq, hnn]

theorem slab_lifting_theorem_proved
    (k m : ℕ) (hk : 0 < k) (S : Fin k → Slab2D)
    (hnonpar : ∀ i j : Fin k, i ≠ j → Real.sin ((S i).angle - (S j).angle) ≠ 0)
    (p : Fin m → Pt2) (r : Fin m → ℝ) (hr : ∀ j : Fin m, 0 < r j)
    (c : Fin m → ℝ)
    (hdisj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (r j₁ + r j₂) ^ 2 < distSq (p j₁) (p j₂))
    (hconc : ∀ j : Fin m, IsStronglyConcaveOn (slabDensity S) (closedDisk (p j) (r j)) (c j))
    (hbdy : ∀ j : Fin m, ∀ y : Pt2, distSq y (p j) = (r j) ^ 2 →
      slabDensity S y < slabDensity S (p j)) :
    ∃ M : EqualWeightGMM2D k, HasAtLeastModes (gmmDensity M) (m + k) := by
  classical
  have hcont_slab : Continuous (slabDensity S) := by
    unfold slabDensity
    fun_prop
  let R : ℝ := 1 + ∑ j : Fin m, (Real.sqrt (distSq (p j) (0, 0)) + r j)
  have hR_pos : 0 < R := by
    have hsum_nn : 0 ≤ ∑ j : Fin m, (Real.sqrt (distSq (p j) (0, 0)) + r j) :=
      Finset.sum_nonneg fun j _ => add_nonneg (Real.sqrt_nonneg _) (hr j).le
    linarith
  have hcore_in_R : ∀ j : Fin m, ∀ x ∈ closedDisk (p j) (r j), distSq x (0, 0) ≤ R ^ 2 := by
    intro j x hx
    have htri := distSq_triangle x (p j) (0, 0)
    have hx_le : Real.sqrt (distSq x (p j)) ≤ r j := by
      rw [Real.sqrt_le_iff]
      exact ⟨(hr j).le, hx⟩
    have hterm_le : Real.sqrt (distSq (p j) (0, 0)) + r j ≤
        ∑ a : Fin m, (Real.sqrt (distSq (p a) (0, 0)) + r a) :=
      Finset.single_le_sum (f := fun a : Fin m => Real.sqrt (distSq (p a) (0, 0)) + r a) (fun a _ => add_nonneg (Real.sqrt_nonneg _) (hr a).le)
        (Finset.mem_univ j)
    have hnorm_le : Real.sqrt (distSq x (0, 0)) ≤ R := by linarith
    have hn : 0 ≤ Real.sqrt (distSq x (0, 0)) := Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt (distSq_nonneg x (0, 0))
    nlinarith only [hnorm_le, hn, hsq, hR_pos]
  let δfun : Fin m → ℝ := fun j =>
    Classical.choose (boundary_gap_of_lt (hr j) hcont_slab.continuousOn (hbdy j))
  have hδpos : ∀ j : Fin m, 0 < δfun j := fun j =>
    (Classical.choose_spec (boundary_gap_of_lt (hr j) hcont_slab.continuousOn (hbdy j))).1
  have hδgap : ∀ j : Fin m, ∀ y : Pt2, distSq y (p j) = (r j) ^ 2 →
      slabDensity S y ≤ slabDensity S (p j) - δfun j := fun j =>
    (Classical.choose_spec (boundary_gap_of_lt (hr j) hcont_slab.continuousOn (hbdy j))).2
  let δ_min : ℝ := if hm : m = 0 then 1 else
    (Finset.univ.image δfun).min' (by
      obtain ⟨j0⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
      exact ⟨δfun j0, Finset.mem_image_of_mem _ (Finset.mem_univ j0)⟩)
  have hδ_min_pos : 0 < δ_min := by
    dsimp [δ_min]
    split_ifs with hm
    · norm_num
    · rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact hδpos j
  have hδ_min_le : ∀ j : Fin m, δ_min ≤ δfun j := by
    intro j
    have hm : m ≠ 0 := Fin.pos_iff_nonempty.mpr ⟨j⟩ |>.ne'
    dsimp [δ_min]
    simp only [hm, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let c_min : ℝ := if hm : m = 0 then 1 else
    (Finset.univ.image c).min' (by
      obtain ⟨j0⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
      exact ⟨c j0, Finset.mem_image_of_mem _ (Finset.mem_univ j0)⟩)
  have hc_min_pos : 0 < c_min := by
    dsimp [c_min]
    split_ifs with hm
    · norm_num
    · rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact (hconc j).1
  have hc_min_le : ∀ j : Fin m, c_min ≤ c j := by
    intro j
    have hm : m ≠ 0 := Fin.pos_iff_nonempty.mpr ⟨j⟩ |>.ne'
    dsimp [c_min]
    simp only [hm, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let d_max : ℝ := 1 + ∑ i : Fin k, |(S i).offset|
  have hd_max_pos : 0 < d_max := by
    have : 0 ≤ ∑ i : Fin k, |(S i).offset| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hd_le : ∀ i : Fin k, |(S i).offset| ≤ d_max := fun i => by
    have := Finset.single_le_sum (fun a _ => abs_nonneg (S a).offset) (Finset.mem_univ i)
    linarith
  let sinPairs : Finset ℝ :=
    (Finset.univ.product Finset.univ |>.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)).image
      (fun p => |Real.sin ((S p.1).angle - (S p.2).angle)|)
  have sinPairs_ne : ¬ k ≤ 1 → sinPairs.Nonempty := fun hk2 => by
    have hgt : 1 < k := by omega
    have hne : (⟨0, hk⟩ : Fin k) ≠ ⟨1, hgt⟩ := by simp [Fin.ext_iff]
    exact ⟨|Real.sin ((S ⟨0, hk⟩).angle - (S ⟨1, hgt⟩).angle)|,
      Finset.mem_image.mpr ⟨(⟨0, hk⟩, ⟨1, hgt⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩,
        rfl⟩⟩
  let s_min : ℝ := if hk2 : k ≤ 1 then 1 else sinPairs.min' (sinPairs_ne hk2)
  have hs_min_pos : 0 < s_min := by
    by_cases hk2 : k ≤ 1
    · dsimp [s_min]; simp only [hk2, ↓reduceDIte]; norm_num
    · dsimp [s_min]; simp only [hk2, ↓reduceDIte]
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨a, b⟩, hab, rfl⟩
      rw [Finset.mem_filter] at hab
      exact abs_pos.mpr (hnonpar a b hab.2)
  have hs_min_le : ∀ i j : Fin k, i ≠ j →
      s_min ≤ |Real.sin ((S i).angle - (S j).angle)| := by
    intro i j hij
    have hk_gt : ¬ (k ≤ 1) := fun hle => hij (Fin.ext (by omega))
    dsimp [s_min]
    simp only [hk_gt, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩, rfl⟩)
  let A_core_val : ℝ := (k : ℝ) * (2 * (R + R ^ 2))
  let A_core_d2 : ℝ := (k : ℝ) * (2 * (R + R ^ 2) + 18)
  let C_off : ℝ := 2 * d_max + 1
  let B_outer_exp : ℝ := max (384 * (k : ℝ) / (s_min ^ 2 / 16) ^ 3) (768 * (k : ℝ) / (s_min ^ 2 / 8) ^ 3)
  let σ : ℝ := 1 + 4 * R + 4 * A_core_val / δ_min + 2 * A_core_d2 / c_min +
    (2 * R + 2) + (2 * d_max + 2) / s_min + 2 * C_off / s_min + B_outer_exp
  have hσ1 : 1 ≤ σ := by
    have : 0 ≤ 4 * R + 4 * A_core_val / δ_min + 2 * A_core_d2 / c_min +
        (2 * R + 2) + (2 * d_max + 2) / s_min + 2 * C_off / s_min + B_outer_exp := by
      dsimp [A_core_val, A_core_d2, C_off, B_outer_exp]; positivity
    linarith
  have hσpos : 0 < σ := by linarith
  have hσR4 : 4 * R ≤ σ := by
    have : 0 ≤ 1 + 4 * A_core_val / δ_min + 2 * A_core_d2 / c_min +
        (2 * R + 2) + (2 * d_max + 2) / s_min + 2 * C_off / s_min + B_outer_exp := by
      dsimp [A_core_val, A_core_d2, C_off, B_outer_exp]; positivity
    linarith
  have hσ_core_val : A_core_val / σ < δ_min / 2 := by
    have h1 : 4 * A_core_val / δ_min < σ := by
      have : 0 < 1 + 4 * R + 2 * A_core_d2 / c_min +
          (2 * R + 2) + (2 * d_max + 2) / s_min + 2 * C_off / s_min + B_outer_exp := by
        dsimp [A_core_val, A_core_d2, C_off, B_outer_exp]; positivity
      linarith
    have h2 : A_core_val ≤ (δ_min / 4) * σ := by
      have := (div_lt_iff₀ hδ_min_pos).mp h1
      linarith
    have h3 : A_core_val / σ ≤ δ_min / 4 := (div_le_iff₀ hσpos).mpr h2
    linarith
  have hσ_core_d2 : A_core_d2 / σ < c_min / 2 := by
    have h1 : 2 * A_core_d2 / c_min < σ := by
      have : 0 < 1 + 4 * R + 4 * A_core_val / δ_min +
          (2 * R + 2) + (2 * d_max + 2) / s_min + 2 * C_off / s_min + B_outer_exp := by
        dsimp [A_core_val, A_core_d2, C_off, B_outer_exp]; positivity
      linarith
    have h2 : A_core_d2 < (c_min / 2) * σ := by
      have := (div_lt_iff₀ hc_min_pos).mp h1
      linarith
    exact (div_lt_iff₀ hσpos).mpr h2
  have hσ_core_sep : 2 * R + 2 ≤ σ := by
    have : 0 ≤ 1 + 4 * R + 4 * A_core_val / δ_min + 2 * A_core_d2 / c_min +
        (2 * d_max + 2) / s_min + 2 * C_off / s_min + B_outer_exp := by
      dsimp [A_core_val, A_core_d2, C_off, B_outer_exp]; positivity
    linarith
  have hσ_outer_sep : (2 * d_max + 2) / s_min ≤ σ := by
    have : 0 ≤ 1 + 4 * R + 4 * A_core_val / δ_min + 2 * A_core_d2 / c_min +
        (2 * R + 2) + 2 * C_off / s_min + B_outer_exp := by
      dsimp [A_core_val, A_core_d2, C_off, B_outer_exp]; positivity
    linarith
  have hσ_other_off : C_off ≤ s_min * σ / 2 := by
    have h1 : 2 * C_off / s_min ≤ σ := by
      have : 0 ≤ 1 + 4 * R + 4 * A_core_val / δ_min + 2 * A_core_d2 / c_min +
          (2 * R + 2) + (2 * d_max + 2) / s_min + B_outer_exp := by
        dsimp [A_core_val, A_core_d2, C_off, B_outer_exp]; positivity
      linarith
    have := (div_le_iff₀ hs_min_pos).mp h1
    linarith
  have hσ_B1 : 384 * (k : ℝ) / (s_min ^ 2 / 16) ^ 3 < σ := by
    have hlt : B_outer_exp < σ := by
      have : 0 < 1 + 4 * R + 4 * A_core_val / δ_min + 2 * A_core_d2 / c_min +
          (2 * R + 2) + (2 * d_max + 2) / s_min + 2 * C_off / s_min := by
        dsimp [A_core_val, A_core_d2, C_off, B_outer_exp]; positivity
      linarith
    have hle : 384 * (k : ℝ) / (s_min ^ 2 / 16) ^ 3 ≤ B_outer_exp := le_max_left _ _
    linarith
  have hσ_B2 : 768 * (k : ℝ) / (s_min ^ 2 / 8) ^ 3 < σ := by
    have hlt : B_outer_exp < σ := by
      have : 0 < 1 + 4 * R + 4 * A_core_val / δ_min + 2 * A_core_d2 / c_min +
          (2 * R + 2) + (2 * d_max + 2) / s_min + 2 * C_off / s_min := by
        dsimp [A_core_val, A_core_d2, C_off, B_outer_exp]; positivity
      linarith
    have hle : 768 * (k : ℝ) / (s_min ^ 2 / 8) ^ 3 ≤ B_outer_exp := le_max_right _ _
    linarith
  have hp_le_R : ∀ q : Fin m, Real.sqrt (distSq (p q) (0, 0)) + r q ≤ R := fun q => by
    have hs := Finset.single_le_sum (f := fun j : Fin m => Real.sqrt (distSq (p j) (0, 0)) + r j)
      (fun j _ => add_nonneg (Real.sqrt_nonneg _) (hr j).le) (Finset.mem_univ q)
    dsimp [R]; linarith
  have hσ_ex : ∃ σ : ℝ,
      1 ≤ σ ∧
      4 * R ≤ σ ∧
      ((k : ℝ) * (2 * (R + R ^ 2))) / σ < δ_min / 2 ∧
      ((k : ℝ) * (2 * (R + R ^ 2) + 18)) / σ < c_min / 2 ∧
      2 * R + 2 ≤ σ ∧
      (2 * d_max + 2) / s_min ≤ σ ∧
      2 * d_max + 1 ≤ s_min * σ / 2 ∧
      384 * (k : ℝ) / (s_min ^ 2 / 16) ^ 3 < σ ∧
      768 * (k : ℝ) / (s_min ^ 2 / 8) ^ 3 < σ :=
    ⟨σ, hσ1, hσR4, hσ_core_val, hσ_core_d2, hσ_core_sep, hσ_outer_sep, hσ_other_off, hσ_B1, hσ_B2⟩
  clear_value σ A_core_val A_core_d2 C_off B_outer_exp R δ_min c_min s_min d_max
  rcases hσ_ex with ⟨σ', hσ1', hσR4', hσ_core_val', hσ_core_d2', hσ_core_sep', hσ_outer_sep',
    hσ_other_off', hσ_B1', hσ_B2'⟩
  have hσpos' : 0 < σ' := by linarith
  let M : EqualWeightGMM2D k := liftedGMM S σ' hσpos'
  refine ⟨M, ?_⟩
  have hgmm_eq : gmmDensity M = fun x => (1 / ((k : ℝ) * (2 * Real.pi * σ'))) * rawSum S σ' x := by
    ext x
    exact gmmDensity_liftedGMM_eq S σ' hσpos' x
  rw [hgmm_eq]
  refine hasAtLeastModes_const_mul (by positivity : 0 < 1 / ((k : ℝ) * (2 * Real.pi * σ'))) ?_
  let p_all : Fin (m + k) → Pt2 := fun a =>
    if h : a.1 < m then p ⟨a.1, h⟩ else liftedMean (S ⟨a.1 - m, by omega⟩) σ'
  let r_all : Fin (m + k) → ℝ := fun a =>
    if h : a.1 < m then r ⟨a.1, h⟩ else (1 / 2 : ℝ)
  let c_all : Fin (m + k) → ℝ := fun a =>
    if h : a.1 < m then Real.exp (-(1 / 2 : ℝ)) * (c ⟨a.1, h⟩ - (k : ℝ) * (2 * (R + R ^ 2) + 18) / σ')
    else 1 / (4 * σ' ^ 2)
  have hr_all : ∀ a : Fin (m + k), 0 < r_all a := fun a => by
    by_cases h : a.1 < m
    · dsimp [r_all]; simp only [h, ↓reduceDIte]; exact hr ⟨a.1, h⟩
    · dsimp [r_all]; simp only [h, ↓reduceDIte]; norm_num
  have hcont_raw : Continuous (rawSum S σ') := by
    unfold rawSum quadLifted normProj tangProj; fun_prop
  have hmu_norm : ∀ i : Fin k, σ' ≤ Real.sqrt (distSq (liftedMean (S i) σ') (0, 0)) := by
    intro i
    have hsq : σ' ^ 2 ≤ distSq (liftedMean (S i) σ') (0, 0) := by
      unfold distSq liftedMean
      have hsc := Real.sin_sq_add_cos_sq (S i).angle
      calc
        σ' ^ 2 = σ' ^ 2 * ((Real.sin (S i).angle) ^ 2 + (Real.cos (S i).angle) ^ 2) := by
          rw [hsc, mul_one]
        _ ≤ ((S i).offset ^ 2 + σ' ^ 2) * ((Real.sin (S i).angle) ^ 2 + (Real.cos (S i).angle) ^ 2) := by
          nlinarith only [sq_nonneg (S i).offset, hsc]
        _ = ((S i).offset * Real.cos (S i).angle - σ' * Real.sin (S i).angle - 0) ^ 2 +
            ((S i).offset * Real.sin (S i).angle + σ' * Real.cos (S i).angle - 0) ^ 2 := by ring
    rw [Real.le_sqrt' hσpos']
    exact hsq
  have hmu_pair : ∀ i j : Fin k, i ≠ j →
      1 < Real.sqrt (distSq (liftedMean (S i) σ') (liftedMean (S j) σ')) := by
    intro i j hij
    let ti : Pt2 := (-σ' * Real.sin (S i).angle, σ' * Real.cos (S i).angle)
    let tj : Pt2 := (-σ' * Real.sin (S j).angle, σ' * Real.cos (S j).angle)
    have hsqrt_t : σ' * s_min ≤ Real.sqrt (distSq ti tj) := by
      have hid : distSq ti tj = σ' ^ 2 * (2 * (1 - Real.cos ((S i).angle - (S j).angle))) := by
        unfold distSq ti tj
        rw [Real.cos_sub]
        have h1 := Real.sin_sq_add_cos_sq (S i).angle
        have h2 := Real.sin_sq_add_cos_sq (S j).angle
        calc
          (-σ' * Real.sin (S i).angle - -σ' * Real.sin (S j).angle) ^ 2 +
              (σ' * Real.cos (S i).angle - σ' * Real.cos (S j).angle) ^ 2
              = σ' ^ 2 * ((Real.sin (S i).angle ^ 2 + Real.cos (S i).angle ^ 2) +
                  (Real.sin (S j).angle ^ 2 + Real.cos (S j).angle ^ 2) -
                  2 * (Real.cos (S i).angle * Real.cos (S j).angle +
                    Real.sin (S i).angle * Real.sin (S j).angle)) := by ring
          _ = σ' ^ 2 * (2 * (1 - (Real.cos (S i).angle * Real.cos (S j).angle +
                Real.sin (S i).angle * Real.sin (S j).angle))) := by rw [h1, h2]; ring
      have hsin : (Real.sin ((S i).angle - (S j).angle)) ^ 2 ≤
          2 * (1 - Real.cos ((S i).angle - (S j).angle)) := by
        have hsc := Real.sin_sq_add_cos_sq ((S i).angle - (S j).angle)
        nlinarith only [hsc, sq_nonneg (1 - Real.cos ((S i).angle - (S j).angle))]
      have hsle : s_min ^ 2 ≤ (Real.sin ((S i).angle - (S j).angle)) ^ 2 := by
        rw [← sq_abs (Real.sin _)]
        exact pow_le_pow_left₀ hs_min_pos.le (hs_min_le i j hij) 2
      have htsq : (σ' * s_min) ^ 2 ≤ distSq ti tj := by
        rw [hid]
        nlinarith only [hsin, hsle, sq_pos_of_pos hσpos']
      rw [Real.le_sqrt' (by positivity)]
      exact htsq
    have hdi : Real.sqrt (distSq ti (liftedMean (S i) σ')) = |(S i).offset| := by
      have heq : distSq ti (liftedMean (S i) σ') = ((S i).offset) ^ 2 := by
        unfold distSq ti liftedMean
        have hsc := Real.sin_sq_add_cos_sq (S i).angle
        calc
          (-σ' * Real.sin (S i).angle - ((S i).offset * Real.cos (S i).angle - σ' * Real.sin (S i).angle)) ^ 2 +
              (σ' * Real.cos (S i).angle - ((S i).offset * Real.sin (S i).angle + σ' * Real.cos (S i).angle)) ^ 2
              = (S i).offset ^ 2 * ((Real.sin (S i).angle) ^ 2 + (Real.cos (S i).angle) ^ 2) := by ring
          _ = ((S i).offset) ^ 2 := by rw [hsc, mul_one]
      rw [heq, Real.sqrt_sq_eq_abs]
    have hdj : Real.sqrt (distSq (liftedMean (S j) σ') tj) = |(S j).offset| := by
      have heq : distSq (liftedMean (S j) σ') tj = ((S j).offset) ^ 2 := by
        unfold distSq tj liftedMean
        have hsc := Real.sin_sq_add_cos_sq (S j).angle
        calc
          ((S j).offset * Real.cos (S j).angle - σ' * Real.sin (S j).angle - -σ' * Real.sin (S j).angle) ^ 2 +
              ((S j).offset * Real.sin (S j).angle + σ' * Real.cos (S j).angle - σ' * Real.cos (S j).angle) ^ 2
              = (S j).offset ^ 2 * ((Real.sin (S j).angle) ^ 2 + (Real.cos (S j).angle) ^ 2) := by ring
          _ = ((S j).offset) ^ 2 := by rw [hsc, mul_one]
      rw [heq, Real.sqrt_sq_eq_abs]
    have htri1 := distSq_triangle ti (liftedMean (S i) σ') tj
    have htri2 := distSq_triangle (liftedMean (S i) σ') (liftedMean (S j) σ') tj
    have hsum_d : |(S i).offset| + |(S j).offset| ≤ 2 * d_max := by linarith [hd_le i, hd_le j]
    have hsm : 2 * d_max + 2 ≤ σ' * s_min := (div_le_iff₀ hs_min_pos).mp hσ_outer_sep'
    linarith
  have hdisj_all : ∀ a b : Fin (m + k), a ≠ b → (r_all a + r_all b) ^ 2 < distSq (p_all a) (p_all b) := by
    intro a b hab
    by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
    · dsimp [p_all, r_all]; simp only [ha, hb, ↓reduceDIte]
      exact hdisj ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun heq => hab (Fin.ext (by simpa using congrArg Fin.val heq)))
    · dsimp [p_all, r_all]; simp only [ha, hb, ↓reduceDIte]
      exact core_outer_disj_aux (hr ⟨a.1, ha⟩) (hp_le_R ⟨a.1, ha⟩) (hmu_norm ⟨b.1 - m, by omega⟩) hσ_core_sep'
    · dsimp [p_all, r_all]; simp only [ha, hb, ↓reduceDIte]
      rw [distSq_comm, add_comm]
      exact core_outer_disj_aux (hr ⟨b.1, hb⟩) (hp_le_R ⟨b.1, hb⟩) (hmu_norm ⟨a.1 - m, by omega⟩) hσ_core_sep'
    · dsimp [p_all, r_all]; simp only [ha, hb, ↓reduceDIte]
      have hij : (⟨a.1 - m, by omega⟩ : Fin k) ≠ ⟨b.1 - m, by omega⟩ := by
        intro heq
        have hv : a.1 - m = b.1 - m := congrArg Fin.val heq
        apply hab
        exact Fin.ext (by omega)
      exact outer_outer_disj_aux (hmu_pair ⟨a.1 - m, by omega⟩ ⟨b.1 - m, by omega⟩ hij)
  refine hasAtLeastModes_of_disjoint_disks (m + k) p_all r_all hr_all c_all hdisj_all
    (fun _ => hcont_raw.continuousOn) ?_ ?_
  · intro a
    by_cases ha : a.1 < m
    · dsimp [p_all, r_all, c_all]; simp only [ha, ↓reduceDIte]
      let j : Fin m := ⟨a.1, ha⟩
      exact core_disk_strong_concave S hσ1' hσR4' hR_pos.le (hcore_in_R j) (hconc j)
        (lt_of_lt_of_le hσ_core_d2' (by linarith [hc_min_le j]))
    · dsimp [p_all, r_all, c_all]; simp only [ha, ↓reduceDIte]
      let i0 : Fin k := ⟨a.1 - m, by omega⟩
      exact outer_disk_strong_concave S i0 hσ1' hs_min_pos (fun j hj => hs_min_le j i0 hj)
        hd_le hσ_other_off' hσ_B1'
  · intro a y hy
    by_cases ha : a.1 < m
    · dsimp [p_all, r_all] at hy ⊢; simp only [ha, ↓reduceDIte] at hy ⊢
      let j : Fin m := ⟨a.1, ha⟩
      exact core_disk_bdy_lt S hσ1' hσR4' hR_pos.le (hcore_in_R j y (le_of_eq hy))
        (hcore_in_R j (p j) (center_mem_closedDisk _ _)) (hδgap j y hy)
        (lt_of_lt_of_le hσ_core_val' (by linarith [hδ_min_le j]))
    · dsimp [p_all, r_all] at hy ⊢; simp only [ha, ↓reduceDIte] at hy ⊢
      let i0 : Fin k := ⟨a.1 - m, by omega⟩
      exact outer_disk_bdy_lt hk S i0 hσ1' hs_min_pos (fun j hj => hs_min_le j i0 hj)
        hd_le hσ_other_off' hσ_B2' hy

end GmmModes
