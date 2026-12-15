module

public import Lemmas.GmmSlabFoundation
public import Lemmas.FanCounting
public import Lemmas.DoubleTriangleCore
public import Lemmas.PsiPhaseTail
public import Lemmas.SlabConcavity
public import Lemmas.SlabBoundaryDrop

@[expose] public section

set_option autoImplicit false

open Set Finset GmmModes

namespace GmmModes

/-- The three exact 120-degree slab normal angles. -/
noncomputable def dtAngle (c : Fin 3) : ℝ :=
  match c with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => Real.pi - Real.pi / 3
  | ⟨2, _⟩ => -(Real.pi - Real.pi / 3)

/-- The integer index set for family `c`. -/
def dtIdxSet (m : ℕ) (c : Fin 3) : Finset ℤ :=
  match c with
  | ⟨0, _⟩ => fam01Idx m
  | ⟨1, _⟩ => fam01Idx m
  | ⟨2, _⟩ => fam2Idx m

lemma dtIdxSet_card (m : ℕ) (hm : 0 < m) (c : Fin 3) : (dtIdxSet m c).card = m := by
  fin_cases c
  · exact fam01Idx_card m hm
  · exact fam01Idx_card m hm
  · exact fam2Idx_card m hm

/-- Enumeration of `dtIdxSet m c` by `Fin m`. -/
noncomputable def dtIdxEquiv (m : ℕ) (hm : 0 < m) (c : Fin 3) : Fin m ≃ dtIdxSet m c :=
  ((dtIdxSet m c).equivFinOfCardEq (dtIdxSet_card m hm c)).symm

/-- The `k`-th integer index in family `c`. -/
noncomputable def dtIdx (m : ℕ) (hm : 0 < m) (c : Fin 3) (k : Fin m) : ℤ :=
  (dtIdxEquiv m hm c k).1

/-- The slab offset for family `c` and integer index `j`. -/
noncomputable def dtOffset (c : Fin 3) (j : ℤ) : ℝ :=
  (27 / 5 : ℝ) * (j : ℝ) + if c = 2 then (27 / 10 : ℝ) else 0

/-- The `3 * m` unfanned exact-120-degree slabs. -/
noncomputable def dtSlabs (m : ℕ) (hm : 0 < m) : Fin (3 * m) → Slab2D :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    ⟨dtAngle p.1, dtOffset p.1 (dtIdx m hm p.1 p.2)⟩

/-- Total number of unfanned core modes. -/
def dtCoreCount (m : ℕ) : ℕ :=
  3 * m ^ 2 + ((upTri m).card + (dnTri m).card)

/-- Directional projection `cos θ_c * x.1 + sin θ_c * x.2`. -/
noncomputable def dtDot (c : Fin 3) (x : Pt2) : ℝ :=
  Real.cos (dtAngle c) * x.1 + Real.sin (dtAngle c) * x.2

lemma dtDot_add (c : Fin 3) (x y : Pt2) :
    dtDot c (x.1 + y.1, x.2 + y.2) = dtDot c x + dtDot c y := by
  unfold dtDot; ring

lemma dtDot_sub (c : Fin 3) (x y : Pt2) :
    dtDot c (x.1 - y.1, x.2 - y.2) = dtDot c x - dtDot c y := by
  unfold dtDot; ring

lemma dtDot_abs_le_sqrt (c : Fin 3) (h : Pt2) :
    |dtDot c h| ≤ Real.sqrt (h.1 ^ 2 + h.2 ^ 2) := by
  unfold dtDot
  have hsq : (Real.cos (dtAngle c) * h.1 + Real.sin (dtAngle c) * h.2) ^ 2 ≤ h.1 ^ 2 + h.2 ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq (dtAngle c)
    nlinarith [sq_nonneg (Real.cos (dtAngle c) * h.2 - Real.sin (dtAngle c) * h.1)]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs] at h1

lemma dtDot_sum_zero (x : Pt2) : dtDot 0 x + dtDot 1 x + dtDot 2 x = 0 :=
  (double_triangle_exact_geometry x.1 x.2).1

lemma dtDot_sq_sum (x : Pt2) :
    dtDot 0 x ^ 2 + dtDot 1 x ^ 2 + dtDot 2 x ^ 2 = (3 / 2 : ℝ) * (x.1 ^ 2 + x.2 ^ 2) :=
  (double_triangle_exact_geometry x.1 x.2).2

lemma distSq_eq_dtDot (x y : Pt2) :
    distSq x y = (2 / 3 : ℝ) *
      ((dtDot 0 x - dtDot 0 y) ^ 2 + (dtDot 1 x - dtDot 1 y) ^ 2 + (dtDot 2 x - dtDot 2 y) ^ 2) := by
  have h := dtDot_sq_sum (x.1 - y.1, x.2 - y.2)
  rw [dtDot_sub, dtDot_sub, dtDot_sub] at h
  unfold distSq
  linarith

/-- Rewriting a sum over `Fin (3 * m)` as a sum over `c : Fin 3` and `j ∈ dtIdxSet m c`. -/
lemma sum_dtSlabs (m : ℕ) (hm : 0 < m) (f : Slab2D → ℝ) :
    ∑ idx : Fin (3 * m), f (dtSlabs m hm idx) =
      ∑ c : Fin 3, ∑ j ∈ dtIdxSet m c, f ⟨dtAngle c, dtOffset c j⟩ := by
  let g : Fin 3 × Fin m → ℝ := fun p => f ⟨dtAngle p.1, dtOffset p.1 (dtIdx m hm p.1 p.2)⟩
  have h1 : (∑ idx : Fin (3 * m), f (dtSlabs m hm idx)) = ∑ p : Fin 3 × Fin m, g p := by
    simpa [dtSlabs, g] using Equiv.sum_comp finProdFinEquiv.symm g
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only [g, dtIdx]
  rw [← Finset.sum_attach (dtIdxSet m c) (fun j => f ⟨dtAngle c, dtOffset c j⟩)]
  exact Equiv.sum_comp (dtIdxEquiv m hm c) (fun j : dtIdxSet m c => f ⟨dtAngle c, dtOffset c j.1⟩)

/-- Shifted phase-tail bound: for any `c : Fin 3`, `x : Pt2`, and `J : Finset ℤ`,
the sum of `ψ(normProj ⟨dtAngle c, dtOffset c j⟩ x)` over `j ∈ J` is at most `47/100`. -/
lemma dt_psi_phase_tail (c : Fin 3) (x : Pt2) (J : Finset ℤ) :
    (∑ j ∈ J, ((normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 - 1) *
      Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) ≤ 47 / 100 := by
  let shift : ℝ := if c = 2 then (27 / 10 : ℝ) else 0
  let z : ℝ := (shift - dtDot c x) / (27 / 5 : ℝ)
  let k : ℤ := Int.floor z
  let a : ℝ := z - (k : ℝ)
  have ha0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le z)
  have ha1 : a ≤ 1 := by
    have hlt := Int.lt_floor_add_one z
    dsimp only [a, k]
    linarith
  let J' : Finset ℤ := J.image (fun j => j + k)
  have h1 : (∑ j ∈ J, ((normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 - 1) *
      Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) ≤
      ∑ j ∈ J, max ((((((j + k : ℤ) : ℝ) + a) * (27 / 5)) ^ 2 - 1) *
        Real.exp (-((((((j + k : ℤ) : ℝ) + a) * (27 / 5)) ^ 2)) / 2)) 0 := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hnorm : normProj ⟨dtAngle c, dtOffset c j⟩ x = -((((j + k : ℤ) : ℝ) + a) * (27 / 5)) := by
      unfold normProj dtOffset
      dsimp only [a, k, z, shift, dtDot]
      push_cast
      ring
    rw [hnorm, neg_sq]
    have harg : -(1 / 2 : ℝ) * ((((j + k : ℤ) : ℝ) + a) * (27 / 5)) ^ 2 =
        -((((((j + k : ℤ) : ℝ) + a) * (27 / 5)) ^ 2)) / 2 := by ring
    rw [harg]
    exact le_max_left _ _
  have h2 : (∑ j ∈ J, max ((((((j + k : ℤ) : ℝ) + a) * (27 / 5)) ^ 2 - 1) *
      Real.exp (-((((((j + k : ℤ) : ℝ) + a) * (27 / 5)) ^ 2)) / 2)) 0) =
      ∑ j' ∈ J', max (((((j' : ℝ) + a) * (27 / 5)) ^ 2 - 1) *
        Real.exp (-(((((j' : ℝ) + a) * (27 / 5)) ^ 2)) / 2)) 0 := by
    dsimp only [J']
    rw [Finset.sum_image]
    intro x1 _ x2 _ hx
    dsimp only at hx
    omega
  exact h1.trans (h2.le.trans (psi_phase_tail_27_5 a ha0 ha1 J'))

/-- Antitonicity of `t ↦ t * exp(-t^2 / 2)` on `[1, ∞)`. -/
private lemma dt_q_anti :
    AntitoneOn (fun t : ℝ => t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (Set.Ici (1 : ℝ)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun z : ℝ => z * Real.exp (-(1 / 2 : ℝ) * z ^ 2))
      ((1 - t ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) t := by
    intro t
    have he : HasDerivAt (fun z : ℝ => -(1 / 2 : ℝ) * z ^ 2) (-t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))) using 1; norm_num; ring
    convert (hasDerivAt_id' t).mul he.exp using 1; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (by fun_prop) ?_ ?_
  · intro t _
    exact (hderiv t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht1 : (1 : ℝ) < t := ht
    rw [(hderiv t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le

/-- Degree-7 Taylor bound for `q(t) ≤ 153/1000` when `117/50 ≤ t`. -/
private lemma dt_q_le_153_1000 {t : ℝ} (ht : (117 / 50 : ℝ) ≤ t) :
    t * Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤ 153 / 1000 := by
  have hmono := dt_q_anti (show (117 / 50 : ℝ) ∈ Set.Ici (1 : ℝ) by norm_num)
    (show t ∈ Set.Ici (1 : ℝ) by show (1 : ℝ) ≤ t; linarith) ht
  refine hmono.trans ?_
  dsimp only
  have hS : (117 / 50 : ℝ) * 1000 / 153 ≤
      ∑ i ∈ Finset.range 8, (((117 / 50 : ℝ) ^ 2 / 2) ^ i / (i.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : (117 / 50 : ℝ) * 1000 / 153 ≤ Real.exp ((117 / 50 : ℝ) ^ 2 / 2) :=
    hS.trans (Real.sum_le_exp_of_nonneg (by positivity) 8)
  have harg : -(1 / 2 : ℝ) * (117 / 50 : ℝ) ^ 2 = -((117 / 50 : ℝ) ^ 2 / 2) := by ring
  rw [harg, Real.exp_neg, ← div_eq_mul_inv]
  rw [div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- Elementary upper bound for `ψ(u) = (u^2 - 1) * exp(-u^2 / 2)` when `|u| ≤ M ≤ 1`. -/
private lemma dt_psi_le_of_abs_le {u M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hu : |u| ≤ M) :
    (u ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤ (M ^ 2 - 1) * (1 - M ^ 2 / 2) := by
  have hu2 : u ^ 2 ≤ M ^ 2 := by
    have h := abs_le.mp hu
    nlinarith
  have hneg : M ^ 2 - 1 ≤ 0 := by nlinarith
  have hexp : 1 - M ^ 2 / 2 ≤ Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ) * u ^ 2)
    linarith
  have hstep1 : (u ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤
      (M ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hstep2 : (M ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤ (M ^ 2 - 1) * (1 - M ^ 2 / 2) :=
    mul_le_mul_of_nonpos_left hexp hneg
  exact hstep1.trans hstep2

/-- Uniform inactive-tail bound for one family `c` around an active index `ja` when `|u_ja| ≤ 1`. -/
private lemma dt_inactive_tails (c : Fin 3) (x : Pt2) (J : Finset ℤ) (ja : ℤ)
    (hu : |normProj ⟨dtAngle c, dtOffset c ja⟩ x| ≤ 1) :
    (∑ j ∈ J.erase ja, (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 *
      Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) ≤ 2 / 799 ∧
    (∑ j ∈ J.erase ja, |normProj ⟨dtAngle c, dtOffset c j⟩ x| *
      Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) ≤ 5 / 8789 := by
  let K : Finset ℤ := (J.erase ja).image (fun j => j - ja)
  have hzero : (0 : ℤ) ∉ K := by
    simp only [K, Finset.mem_image, Finset.mem_erase]
    rintro ⟨j, ⟨hne, _⟩, h0⟩
    omega
  let u : ℤ → ℝ := fun k => normProj ⟨dtAngle c, dtOffset c (ja + k)⟩ x
  have hfar : ∀ k ∈ K, (22 / 5 : ℝ) * (k.natAbs : ℝ) ≤ |u k| := by
    intro k hk
    have hk0 : k ≠ 0 := fun h => hzero (h ▸ hk)
    have hkn : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk0
    have hdiff : u k = normProj ⟨dtAngle c, dtOffset c ja⟩ x - (27 / 5 : ℝ) * (k : ℝ) := by
      dsimp only [u]
      unfold normProj dtOffset
      push_cast
      ring
    have habs_k : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      rfl
    have htri : (27 / 5 : ℝ) * (k.natAbs : ℝ) - |normProj ⟨dtAngle c, dtOffset c ja⟩ x| ≤ |u k| := by
      rw [hdiff]
      have h1 := abs_sub_abs_le_abs_sub ((27 / 5 : ℝ) * (k : ℝ)) (normProj ⟨dtAngle c, dtOffset c ja⟩ x)
      rw [abs_sub_comm] at h1
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 5), habs_k] at h1
      linarith
    linarith
  have htails := double_triangle_lattice_tails K u hzero hfar
  have hinj : Set.InjOn (fun j : ℤ => j - ja) (J.erase ja : Set ℤ) := by
    intro j1 _ j2 _ h
    dsimp only at h
    omega
  have heq1 : (∑ j ∈ J.erase ja, (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 *
      Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) =
      ∑ k ∈ K, (u k) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (u k) ^ 2) := by
    dsimp only [K]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [u]
    have hj : ja + (j - ja) = j := by ring
    rw [hj]
  have heq2 : (∑ j ∈ J.erase ja, |normProj ⟨dtAngle c, dtOffset c j⟩ x| *
      Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) =
      ∑ k ∈ K, |u k| * Real.exp (-(1 / 2 : ℝ) * (u k) ^ 2) := by
    dsimp only [K]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [u]
    have hj : ja + (j - ja) = j := by ring
    rw [hj]
  rw [heq1, heq2]
  exact htails

/-! ### Part 1: Cross-Family Intersections (`3 * m^2` core modes) -/

/-- The three cross-family pairs `(pairA p, pairB p)` with third family `pairC p`. -/
def pairA (p : Fin 3) : Fin 3 :=
  match p with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1

def pairB (p : Fin 3) : Fin 3 :=
  match p with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2

def pairC (p : Fin 3) : Fin 3 :=
  match p with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0

private lemma pairC_eq_pairA_or_pairB (p1 p2 : Fin 3) (h : p1 ≠ p2) :
    pairC p2 = pairA p1 ∨ pairC p2 = pairB p1 := by
  fin_cases p1 <;> fin_cases p2 <;> simp_all [pairA, pairB, pairC]

private lemma one_le_abs_int_cast {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

lemma sum_fin3_pair (p : Fin 3) (f : Fin 3 → ℝ) :
    (∑ c : Fin 3, f c) = f (pairA p) + f (pairB p) + f (pairC p) := by
  fin_cases p <;> simp [Fin.sum_univ_three, pairA, pairB, pairC] <;> ring

lemma dtOffset_sum_triple (p : Fin 3) (ja jb jc : ℤ) :
    dtOffset (pairA p) ja + dtOffset (pairB p) jb + dtOffset (pairC p) jc =
      (27 / 5 : ℝ) * ((ja + jb + jc : ℤ) : ℝ) + 27 / 10 := by
  fin_cases p <;> simp [pairA, pairB, pairC, dtOffset] <;> ring

/-- Affine coordinate map `(u, v) ↦ x` with `u = normProj (pairA p, ja) x` and `v = normProj (pairB p, jb) x`. -/
noncomputable def crossPt (p : Fin 3) (ja jb : ℤ) (u v : ℝ) : Pt2 :=
  match p with
  | ⟨0, _⟩ =>
      (dtOffset 0 ja + u, (2 * (dtOffset 1 jb + v) + (dtOffset 0 ja + u)) / Real.sqrt 3)
  | ⟨1, _⟩ =>
      (dtOffset 0 ja + u, -(2 * (dtOffset 2 jb + v) + (dtOffset 0 ja + u)) / Real.sqrt 3)
  | ⟨2, _⟩ =>
      (-((dtOffset 1 ja + u) + (dtOffset 2 jb + v)),
        ((dtOffset 1 ja + u) - (dtOffset 2 jb + v)) / Real.sqrt 3)

lemma dtDot_crossPt_A (p : Fin 3) (ja jb : ℤ) (u v : ℝ) :
    dtDot (pairA p) (crossPt p ja jb u v) = dtOffset (pairA p) ja + u := by
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  fin_cases p
  · simp [pairA, crossPt, dtDot, dtAngle]
  · simp [pairA, crossPt, dtDot, dtAngle]
  · simp [pairA, crossPt, dtDot, dtAngle, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp [hsq]; ring

lemma dtDot_crossPt_B (p : Fin 3) (ja jb : ℤ) (u v : ℝ) :
    dtDot (pairB p) (crossPt p ja jb u v) = dtOffset (pairB p) jb + v := by
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  fin_cases p <;>
    (simp [pairB, crossPt, dtDot, dtAngle, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; field_simp [hsq]; ring)

lemma dtDot_crossPt_C (p : Fin 3) (ja jb : ℤ) (u v : ℝ) :
    dtDot (pairC p) (crossPt p ja jb u v) = -(dtOffset (pairA p) ja + dtOffset (pairB p) jb + u + v) := by
  have h0 := dtDot_sum_zero (crossPt p ja jb u v)
  have hsum : dtDot (pairA p) (crossPt p ja jb u v) + dtDot (pairB p) (crossPt p ja jb u v) +
      dtDot (pairC p) (crossPt p ja jb u v) = 0 := by
    have h1 := sum_fin3_pair p (fun c => dtDot c (crossPt p ja jb u v))
    rw [Fin.sum_univ_three] at h1
    linarith
  rw [dtDot_crossPt_A, dtDot_crossPt_B] at hsum
  linarith

lemma crossPt_eq_of_dtDot (p : Fin 3) (ja jb : ℤ) (x : Pt2) :
    crossPt p ja jb (dtDot (pairA p) x - dtOffset (pairA p) ja)
      (dtDot (pairB p) x - dtOffset (pairB p) jb) = x := by
  set y := crossPt p ja jb (dtDot (pairA p) x - dtOffset (pairA p) ja)
    (dtDot (pairB p) x - dtOffset (pairB p) jb)
  have hA : dtDot (pairA p) y = dtDot (pairA p) x := by
    dsimp only [y]; rw [dtDot_crossPt_A]; ring
  have hB : dtDot (pairB p) y = dtDot (pairB p) x := by
    dsimp only [y]; rw [dtDot_crossPt_B]; ring
  have hC : dtDot (pairC p) y = dtDot (pairC p) x := by
    have hy := sum_fin3_pair p (fun c => dtDot c y)
    have hx := sum_fin3_pair p (fun c => dtDot c x)
    rw [Fin.sum_univ_three] at hy hx
    have h0y := dtDot_sum_zero y
    have h0x := dtDot_sum_zero x
    linarith
  have hd0 : distSq y x = 0 := by
    rw [distSq_eq_dtDot]
    have hsum : (dtDot 0 y - dtDot 0 x) ^ 2 + (dtDot 1 y - dtDot 1 x) ^ 2 +
        (dtDot 2 y - dtDot 2 x) ^ 2 = 0 := by
      have hs := sum_fin3_pair p (fun c => (dtDot c y - dtDot c x) ^ 2)
      rw [Fin.sum_univ_three] at hs
      rw [hA, hB, hC] at hs
      linarith
    rw [hsum]; ring
  exact (distSq_eq_zero y x).mp hd0

/-- Third-family gradient perturbation on `[-9/50, 9/50]^2` is bounded by `153/1000 + 5/8789`. -/
private lemma dt_third_family_grad_bound (p : Fin 3) (ja jb : ℤ) (J : Finset ℤ)
    {u v : ℝ} (hu : |u| ≤ 9 / 50) (hv : |v| ≤ 9 / 50) :
    |∑ j ∈ J, normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v) *
      Real.exp (-(1 / 2 : ℝ) *
        (normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v)) ^ 2)| ≤
      153 / 1000 + 5 / 8789 := by
  let x := crossPt p ja jb u v
  let w : ℤ → ℝ := fun j => normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ x
  let q : ℤ → ℝ := fun j => w j * Real.exp (-(1 / 2 : ℝ) * (w j) ^ 2)
  have hw : ∀ j : ℤ, w j = -((27 / 5 : ℝ) * ((ja + jb + j : ℤ) : ℝ) + 27 / 10 + u + v) := by
    intro j
    dsimp only [w, x]
    unfold normProj
    change dtDot (pairC p) (crossPt p ja jb u v) - dtOffset (pairC p) j = _
    rw [dtDot_crossPt_C]
    have ht := dtOffset_sum_triple p ja jb j
    linarith
  have huv : |u + v| ≤ 9 / 25 := by
    have h1 := abs_add_le u v
    linarith
  have huv' := abs_le.mp huv
  let Snear : Finset ℤ := J.filter (fun j => ja + jb + j = 0 ∨ ja + jb + j = -1)
  let Sfar : Finset ℤ := J.filter (fun j => ¬(ja + jb + j = 0 ∨ ja + jb + j = -1))
  have hsplit : (∑ j ∈ Snear, q j) + (∑ j ∈ Sfar, q j) = ∑ j ∈ J, q j :=
    Finset.sum_filter_add_sum_filter_not J _ q
  have hnear : |∑ j ∈ Snear, q j| ≤ 153 / 1000 := by
    let S0 : Finset ℤ := Snear.filter (fun j => ja + jb + j = 0)
    let Sm1 : Finset ℤ := Snear.filter (fun j => ¬(ja + jb + j = 0))
    have hsp : (∑ j ∈ S0, q j) + (∑ j ∈ Sm1, q j) = ∑ j ∈ Snear, q j :=
      Finset.sum_filter_add_sum_filter_not Snear _ q
    have hS0_sub : S0 ⊆ {-(ja + jb)} := by
      intro j hj
      simp only [S0, Finset.mem_filter, Finset.mem_singleton] at hj ⊢
      omega
    have hSm1_sub : Sm1 ⊆ {-(ja + jb) - 1} := by
      intro j hj
      simp only [Sm1, Snear, Finset.mem_filter, Finset.mem_singleton] at hj ⊢
      omega
    have hq0_le : -(153 / 1000 : ℝ) ≤ q (-(ja + jb)) ∧ q (-(ja + jb)) ≤ 0 := by
      have hw0 : w (-(ja + jb)) = -(27 / 10 + u + v) := by
        rw [hw]; push_cast; ring
      have hpos : (117 / 50 : ℝ) ≤ 27 / 10 + u + v := by linarith [huv'.1]
      have hqbound := dt_q_le_153_1000 hpos
      dsimp only [q]
      rw [hw0, neg_sq]
      constructor
      · linarith
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have hqm1_le : (0 : ℝ) ≤ q (-(ja + jb) - 1) ∧ q (-(ja + jb) - 1) ≤ 153 / 1000 := by
      have hwm1 : w (-(ja + jb) - 1) = 27 / 10 - (u + v) := by
        rw [hw]; push_cast; ring
      have hpos : (117 / 50 : ℝ) ≤ 27 / 10 - (u + v) := by linarith [huv'.2]
      have hqbound := dt_q_le_153_1000 hpos
      dsimp only [q]
      rw [hwm1]
      constructor
      · exact mul_nonneg (by linarith) (Real.exp_pos _).le
      · exact hqbound
    have hS0_bounds : -(153 / 1000 : ℝ) ≤ ∑ j ∈ S0, q j ∧ ∑ j ∈ S0, q j ≤ 0 := by
      rcases Finset.subset_singleton_iff.mp hS0_sub with h | h
      · rw [h]; simp; norm_num
      · rw [h, Finset.sum_singleton]; exact hq0_le
    have hSm1_bounds : (0 : ℝ) ≤ ∑ j ∈ Sm1, q j ∧ ∑ j ∈ Sm1, q j ≤ 153 / 1000 := by
      rcases Finset.subset_singleton_iff.mp hSm1_sub with h | h
      · rw [h]; simp; norm_num
      · rw [h, Finset.sum_singleton]; exact hqm1_le
    rw [← hsp, abs_le]
    constructor <;> linarith
  have hfar : |∑ j ∈ Sfar, q j| ≤ 5 / 8789 := by
    let phi : ℤ → ℤ := fun j => if 1 ≤ ja + jb + j then ja + jb + j else ja + jb + j + 1
    let K : Finset ℤ := Sfar.image phi
    have hzero : (0 : ℤ) ∉ K := by
      simp only [K, Sfar, Finset.mem_image, Finset.mem_filter, phi]
      rintro ⟨j, ⟨_, hne⟩, h0⟩
      split_ifs at h0 <;> omega
    have hinj : Set.InjOn phi (Sfar : Set ℤ) := by
      intro j1 hj1 j2 hj2 h
      simp only [Finset.mem_coe, Sfar, Finset.mem_filter] at hj1 hj2
      dsimp only [phi] at h
      split_ifs at h <;> omega
    let wf : ℤ → ℝ := fun k =>
      if 1 ≤ k then -((27 / 5 : ℝ) * (k : ℝ) + 27 / 10 + u + v)
      else -((27 / 5 : ℝ) * ((k - 1 : ℤ) : ℝ) + 27 / 10 + u + v)
    have hwf_far : ∀ k ∈ K, (22 / 5 : ℝ) * (k.natAbs : ℝ) ≤ |wf k| := by
      intro k hk
      have hk0 : k ≠ 0 := fun h => hzero (h ▸ hk)
      dsimp only [wf]
      split_ifs with h1
      · have hkn : (k.natAbs : ℝ) = (k : ℝ) := by
          have h2 : (k.natAbs : ℤ) = k := by omega
          have h3 : ((k.natAbs : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast h2
          simpa using h3
        have hpos : (0 : ℝ) < (27 / 5 : ℝ) * (k : ℝ) + 27 / 10 + u + v := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
          linarith [huv'.1]
        rw [abs_neg, abs_of_pos hpos, hkn]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
        linarith [huv'.1]
      · have hkneg : k ≤ -1 := by omega
        have hkn : (k.natAbs : ℝ) = -(k : ℝ) := by
          have h2 : (k.natAbs : ℤ) = -k := by omega
          have h3 : ((k.natAbs : ℤ) : ℝ) = ((-k : ℤ) : ℝ) := by exact_mod_cast h2
          simpa using h3
        have hpos : (0 : ℝ) < -((27 / 5 : ℝ) * ((k - 1 : ℤ) : ℝ) + 27 / 10 + u + v) := by
          push_cast
          have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast hkneg
          linarith [huv'.2]
        rw [abs_of_pos hpos, hkn]
        push_cast
        have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast hkneg
        linarith [huv'.2]
    have htails := (double_triangle_lattice_tails K wf hzero hwf_far).2
    have hsum_abs : (∑ j ∈ Sfar, |q j|) = ∑ k ∈ K, |wf k| * Real.exp (-(1 / 2 : ℝ) * (wf k) ^ 2) := by
      dsimp only [K]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Sfar, Finset.mem_filter] at hj
      have hw_eq : w j = wf (phi j) := by
        rw [hw]
        dsimp only [phi, wf]
        by_cases h1 : 1 ≤ ja + jb + j
        · simp only [h1, ↓reduceIte]
        · have hle : ¬ (1 ≤ ja + jb + j + 1) := by omega
          simp only [h1, hle, ↓reduceIte]
          have : ja + jb + j + 1 - 1 = ja + jb + j := by ring
          rw [this]
      dsimp only [q]
      rw [hw_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (Finset.abs_sum_le_sum_abs q Sfar).trans (hsum_abs.le.trans htails)
  rw [← hsplit]
  exact (abs_add_le _ _).trans (add_le_add hnear hfar)

/-- Hessian bound on `[-9/50, 9/50]^2` around a cross-family intersection `(p, ja, jb)`. -/
private lemma dt_cross_hessian (m : ℕ) (hm : 0 < m) (p : Fin 3) {ja jb : ℤ}
    (hja : ja ∈ dtIdxSet m (pairA p)) (hjb : jb ∈ dtIdxSet m (pairB p))
    {x : Pt2}
    (hu : |normProj ⟨dtAngle (pairA p), dtOffset (pairA p) ja⟩ x| ≤ 9 / 50)
    (hv : |normProj ⟨dtAngle (pairB p), dtOffset (pairB p) jb⟩ x| ≤ 9 / 50)
    (h : Pt2) :
    (∑ i : Fin (3 * m), ((normProj (dtSlabs m hm i) x) ^ 2 - 1) *
      Real.exp (-(1 / 2 : ℝ) * (normProj (dtSlabs m hm i) x) ^ 2) *
      (Real.cos (dtSlabs m hm i).angle * h.1 + Real.sin (dtSlabs m hm i).angle * h.2) ^ 2) ≤
      -(7 / 2000 : ℝ) * (h.1 ^ 2 + h.2 ^ 2) := by
  rw [sum_dtSlabs m hm (fun s => ((normProj s x) ^ 2 - 1) *
    Real.exp (-(1 / 2 : ℝ) * (normProj s x) ^ 2) *
    (Real.cos s.angle * h.1 + Real.sin s.angle * h.2) ^ 2)]
  rw [sum_fin3_pair p]
  have hfam_le : ∀ (c : Fin 3) (jc : ℤ), jc ∈ dtIdxSet m c →
      |normProj ⟨dtAngle c, dtOffset c jc⟩ x| ≤ 9 / 50 →
      (∑ j ∈ dtIdxSet m c, ((normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) ≤ -(947 / 1000 : ℝ) := by
    intro c jc hjc huc
    rw [← Finset.add_sum_erase _ _ hjc]
    have hact := dt_psi_le_of_abs_le (M := 9 / 50) (by norm_num) (by norm_num) huc
    have htail := (dt_inactive_tails c x (dtIdxSet m c) jc (by linarith)).1
    have hsum_le : (∑ j ∈ (dtIdxSet m c).erase jc, ((normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) ≤
        ∑ j ∈ (dtIdxSet m c).erase jc, (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 *
        Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have he := (Real.exp_pos (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)).le
      nlinarith
    linarith
  have hA := hfam_le (pairA p) ja hja hu
  have hB := hfam_le (pairB p) jb hjb hv
  have hC := dt_psi_phase_tail (pairC p) x (dtIdxSet m (pairC p))
  have hpull : ∀ c : Fin 3,
      (∑ j ∈ dtIdxSet m c, ((normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2) *
        (dtDot c h) ^ 2) =
      (∑ j ∈ dtIdxSet m c, ((normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) * (dtDot c h) ^ 2 := by
    intro c; rw [← Finset.sum_mul]
  change (∑ j ∈ dtIdxSet m (pairA p), _ * (dtDot (pairA p) h) ^ 2) +
    (∑ j ∈ dtIdxSet m (pairB p), _ * (dtDot (pairB p) h) ^ 2) +
    (∑ j ∈ dtIdxSet m (pairC p), _ * (dtDot (pairC p) h) ^ 2) ≤ _
  rw [hpull, hpull, hpull]
  have hstep : _ ≤ -(947 / 1000 : ℝ) * (dtDot (pairA p) h) ^ 2 +
      -(947 / 1000 : ℝ) * (dtDot (pairB p) h) ^ 2 + (47 / 100 : ℝ) * (dtDot (pairC p) h) ^ 2 :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hB (sq_nonneg _)))
      (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  have hsum0 : dtDot (pairA p) h + dtDot (pairB p) h + dtDot (pairC p) h = 0 := by
    have h1 := sum_fin3_pair p (fun c => dtDot c h)
    rw [Fin.sum_univ_three] at h1
    linarith [dtDot_sum_zero h]
  have hsq : dtDot (pairA p) h ^ 2 + dtDot (pairB p) h ^ 2 + dtDot (pairC p) h ^ 2 =
      (3 / 2 : ℝ) * (h.1 ^ 2 + h.2 ^ 2) := by
    have h1 := sum_fin3_pair p (fun c => dtDot c h ^ 2)
    rw [Fin.sum_univ_three] at h1
    linarith [dtDot_sq_sum h]
  have hCsq : dtDot (pairC p) h ^ 2 ≤ 2 * (dtDot (pairA p) h ^ 2 + dtDot (pairB p) h ^ 2) := by
    have heq : dtDot (pairC p) h = -(dtDot (pairA p) h + dtDot (pairB p) h) := by linarith
    rw [heq]
    nlinarith [sq_nonneg (dtDot (pairA p) h - dtDot (pairB p) h)]
  linarith

/-- Cross-family intersection certificate: interior mode `p0`, radius `0 < r ≤ 1/25`,
concavity constant `7/2000`, Hessian bound, and strict boundary drop. -/
private lemma dt_cross_mode_cert (m : ℕ) (hm : 0 < m) (p : Fin 3) {ja jb : ℤ}
    (hja : ja ∈ dtIdxSet m (pairA p)) (hjb : jb ∈ dtIdxSet m (pairB p)) :
    ∃ (p0 : Pt2) (r : ℝ), 0 < r ∧ r ≤ 1 / 25 ∧
      |dtDot (pairA p) p0 - dtOffset (pairA p) ja| < 9 / 50 ∧
      |dtDot (pairB p) p0 - dtOffset (pairB p) jb| < 9 / 50 ∧
      (∀ x ∈ closedDisk p0 r, ∀ h : Pt2,
        (∑ i : Fin (3 * m), ((normProj (dtSlabs m hm i) x) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (dtSlabs m hm i) x) ^ 2) *
          (Real.cos (dtSlabs m hm i).angle * h.1 + Real.sin (dtSlabs m hm i).angle * h.2) ^ 2) ≤
          -(7 / 2000 : ℝ) * (h.1 ^ 2 + h.2 ^ 2)) ∧
      (∀ y : Pt2, distSq y p0 = r ^ 2 →
        slabDensity (dtSlabs m hm) y < slabDensity (dtSlabs m hm) p0) := by
  let F : ℝ × ℝ → ℝ := fun q => slabDensity (dtSlabs m hm) (crossPt p ja jb q.1 q.2)
  have hF_eq : ∀ u v : ℝ, F (u, v) =
      (∑ j ∈ dtIdxSet m (pairA p), Real.exp (-(1 / 2 : ℝ) * (u + (dtOffset (pairA p) ja - dtOffset (pairA p) j)) ^ 2)) +
      (∑ j ∈ dtIdxSet m (pairB p), Real.exp (-(1 / 2 : ℝ) * (v + (dtOffset (pairB p) jb - dtOffset (pairB p) j)) ^ 2)) +
      (∑ j ∈ dtIdxSet m (pairC p), Real.exp (-(1 / 2 : ℝ) * (-(u + v + dtOffset (pairA p) ja + dtOffset (pairB p) jb + dtOffset (pairC p) j)) ^ 2)) := by
    intro u v
    dsimp only [F]
    unfold slabDensity
    change (∑ i : Fin (3 * m), Real.exp (-(1 / 2 : ℝ) * (normProj (dtSlabs m hm i) (crossPt p ja jb u v)) ^ 2)) = _
    rw [sum_dtSlabs m hm (fun s => Real.exp (-(1 / 2 : ℝ) * (normProj s (crossPt p ja jb u v)) ^ 2))]
    rw [sum_fin3_pair p]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        unfold normProj
        change Real.exp (-(1 / 2 : ℝ) * (dtDot (pairA p) (crossPt p ja jb u v) - dtOffset (pairA p) j) ^ 2) = _
        rw [dtDot_crossPt_A]; congr 2; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        unfold normProj
        change Real.exp (-(1 / 2 : ℝ) * (dtDot (pairB p) (crossPt p ja jb u v) - dtOffset (pairB p) j) ^ 2) = _
        rw [dtDot_crossPt_B]; congr 2; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      unfold normProj
      change Real.exp (-(1 / 2 : ℝ) * (dtDot (pairC p) (crossPt p ja jb u v) - dtOffset (pairC p) j) ^ 2) = _
      rw [dtDot_crossPt_C]; congr 2; ring
  have hcont : Continuous F := by
    have h1 : F = fun q : ℝ × ℝ =>
      (∑ j ∈ dtIdxSet m (pairA p), Real.exp (-(1 / 2 : ℝ) * (q.1 + (dtOffset (pairA p) ja - dtOffset (pairA p) j)) ^ 2)) +
      (∑ j ∈ dtIdxSet m (pairB p), Real.exp (-(1 / 2 : ℝ) * (q.2 + (dtOffset (pairB p) jb - dtOffset (pairB p) j)) ^ 2)) +
      (∑ j ∈ dtIdxSet m (pairC p), Real.exp (-(1 / 2 : ℝ) * (-(q.1 + q.2 + dtOffset (pairA p) ja + dtOffset (pairB p) jb + dtOffset (pairC p) j)) ^ 2)) := by
      ext ⟨u, v⟩; exact hF_eq u v
    rw [h1]
    fun_prop
  have hdu : ∀ u v : ℝ, HasDerivAt (fun t => F (t, v))
      (-(∑ j ∈ dtIdxSet m (pairA p), normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb u v) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb u v)) ^ 2)) +
       (∑ j ∈ dtIdxSet m (pairC p), normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v)) ^ 2))) u := by
    intro u v
    have hfun : (fun t => F (t, v)) = fun t =>
      (∑ j ∈ dtIdxSet m (pairA p), Real.exp (-(1 / 2 : ℝ) * (t + (dtOffset (pairA p) ja - dtOffset (pairA p) j)) ^ 2)) +
      (∑ j ∈ dtIdxSet m (pairB p), Real.exp (-(1 / 2 : ℝ) * (v + (dtOffset (pairB p) jb - dtOffset (pairB p) j)) ^ 2)) +
      (∑ j ∈ dtIdxSet m (pairC p), Real.exp (-(1 / 2 : ℝ) * (-(t + v + dtOffset (pairA p) ja + dtOffset (pairB p) jb + dtOffset (pairC p) j)) ^ 2)) := by
      ext t; exact hF_eq t v
    rw [hfun]
    have hA : HasDerivAt (fun t => ∑ j ∈ dtIdxSet m (pairA p),
        Real.exp (-(1 / 2 : ℝ) * (t + (dtOffset (pairA p) ja - dtOffset (pairA p) j)) ^ 2))
        (∑ j ∈ dtIdxSet m (pairA p), -(normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb u v) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb u v)) ^ 2))) u := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => t + (dtOffset (pairA p) ja - dtOffset (pairA p) j)) 1 u :=
        (hasDerivAt_id' u).add_const _
      have hexp := ((hlin.pow 2).const_mul (-(1 / 2 : ℝ))).exp
      convert hexp using 1
      have hw : normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb u v) =
          u + (dtOffset (pairA p) ja - dtOffset (pairA p) j) := by
        unfold normProj
        change dtDot (pairA p) (crossPt p ja jb u v) - dtOffset (pairA p) j = _
        rw [dtDot_crossPt_A]; ring
      rw [hw]; norm_num; ring
    have hB : HasDerivAt (fun _ : ℝ => ∑ j ∈ dtIdxSet m (pairB p),
        Real.exp (-(1 / 2 : ℝ) * (v + (dtOffset (pairB p) jb - dtOffset (pairB p) j)) ^ 2)) 0 u :=
      hasDerivAt_const u _
    have hC : HasDerivAt (fun t => ∑ j ∈ dtIdxSet m (pairC p),
        Real.exp (-(1 / 2 : ℝ) * (-(t + v + dtOffset (pairA p) ja + dtOffset (pairB p) jb + dtOffset (pairC p) j)) ^ 2))
        (∑ j ∈ dtIdxSet m (pairC p), normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v)) ^ 2)) u := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => -(t + v + dtOffset (pairA p) ja + dtOffset (pairB p) jb + dtOffset (pairC p) j)) (-1) u := by
        exact (((((hasDerivAt_id' u).add_const v).add_const _).add_const _).add_const _).neg
      have hexp := ((hlin.pow 2).const_mul (-(1 / 2 : ℝ))).exp
      convert hexp using 1
      have hw : normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v) =
          -(u + v + dtOffset (pairA p) ja + dtOffset (pairB p) jb + dtOffset (pairC p) j) := by
        unfold normProj
        change dtDot (pairC p) (crossPt p ja jb u v) - dtOffset (pairC p) j = _
        rw [dtDot_crossPt_C]; ring
      rw [hw]; norm_num; ring
    convert (hA.add hB).add hC using 1
    rw [Finset.sum_neg_distrib]; ring
  have hdv : ∀ u v : ℝ, HasDerivAt (fun t => F (u, t))
      (-(∑ j ∈ dtIdxSet m (pairB p), normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u v) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u v)) ^ 2)) +
       (∑ j ∈ dtIdxSet m (pairC p), normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v)) ^ 2))) v := by
    intro u v
    have hfun : (fun t => F (u, t)) = fun t =>
      (∑ j ∈ dtIdxSet m (pairA p), Real.exp (-(1 / 2 : ℝ) * (u + (dtOffset (pairA p) ja - dtOffset (pairA p) j)) ^ 2)) +
      (∑ j ∈ dtIdxSet m (pairB p), Real.exp (-(1 / 2 : ℝ) * (t + (dtOffset (pairB p) jb - dtOffset (pairB p) j)) ^ 2)) +
      (∑ j ∈ dtIdxSet m (pairC p), Real.exp (-(1 / 2 : ℝ) * (-(u + t + dtOffset (pairA p) ja + dtOffset (pairB p) jb + dtOffset (pairC p) j)) ^ 2)) := by
      ext t; exact hF_eq u t
    rw [hfun]
    have hA : HasDerivAt (fun _ : ℝ => ∑ j ∈ dtIdxSet m (pairA p),
        Real.exp (-(1 / 2 : ℝ) * (u + (dtOffset (pairA p) ja - dtOffset (pairA p) j)) ^ 2)) 0 v :=
      hasDerivAt_const v _
    have hB : HasDerivAt (fun t => ∑ j ∈ dtIdxSet m (pairB p),
        Real.exp (-(1 / 2 : ℝ) * (t + (dtOffset (pairB p) jb - dtOffset (pairB p) j)) ^ 2))
        (∑ j ∈ dtIdxSet m (pairB p), -(normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u v) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u v)) ^ 2))) v := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => t + (dtOffset (pairB p) jb - dtOffset (pairB p) j)) 1 v :=
        (hasDerivAt_id' v).add_const _
      have hexp := ((hlin.pow 2).const_mul (-(1 / 2 : ℝ))).exp
      convert hexp using 1
      have hw : normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u v) =
          v + (dtOffset (pairB p) jb - dtOffset (pairB p) j) := by
        unfold normProj
        change dtDot (pairB p) (crossPt p ja jb u v) - dtOffset (pairB p) j = _
        rw [dtDot_crossPt_B]; ring
      rw [hw]; norm_num; ring
    have hC : HasDerivAt (fun t => ∑ j ∈ dtIdxSet m (pairC p),
        Real.exp (-(1 / 2 : ℝ) * (-(u + t + dtOffset (pairA p) ja + dtOffset (pairB p) jb + dtOffset (pairC p) j)) ^ 2))
        (∑ j ∈ dtIdxSet m (pairC p), normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v)) ^ 2)) v := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => -(u + t + dtOffset (pairA p) ja + dtOffset (pairB p) jb + dtOffset (pairC p) j)) (-1) v := by
        exact (((((hasDerivAt_id' v).const_add u).add_const _).add_const _).add_const _).neg
      have hexp := ((hlin.pow 2).const_mul (-(1 / 2 : ℝ))).exp
      convert hexp using 1
      have hw : normProj ⟨dtAngle (pairC p), dtOffset (pairC p) j⟩ (crossPt p ja jb u v) =
          -(u + v + dtOffset (pairA p) ja + dtOffset (pairB p) jb + dtOffset (pairC p) j) := by
        unfold normProj
        change dtDot (pairC p) (crossPt p ja jb u v) - dtOffset (pairC p) j = _
        rw [dtDot_crossPt_C]; ring
      rw [hw]; norm_num; ring
    convert (hA.add hB).add hC using 1
    rw [Finset.sum_neg_distrib]; ring
  have hstrip : ∀ (t : ℝ), 17 / 100 < t → t < 9 / 50 →
      (153 / 1000 : ℝ) + 10 / 8789 < t * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    intro t ht1 ht2
    have hexp : 1 - (9 / 50 : ℝ) ^ 2 / 2 ≤ Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ) * t ^ 2)
      nlinarith
    nlinarith
  have hxlo : ∀ v ∈ Set.Icc (-(9 / 50 : ℝ)) (9 / 50),
      ∀ t ∈ Set.Ioo (-(9 / 50 : ℝ)) (-(9 / 50) + 1 / 100), 0 < deriv (fun u => F (u, v)) t := by
    intro v hv t ht
    rw [(hdu t v).deriv]
    have ht_abs : |t| ≤ 9 / 50 := abs_le.mpr ⟨le_of_lt ht.1, by linarith [ht.2]⟩
    have hv_abs : |v| ≤ 9 / 50 := abs_le.mpr hv
    rw [← Finset.add_sum_erase _ _ hja]
    have hwa : normProj ⟨dtAngle (pairA p), dtOffset (pairA p) ja⟩ (crossPt p ja jb t v) = t := by
      unfold normProj; change dtDot (pairA p) (crossPt p ja jb t v) - dtOffset (pairA p) ja = t
      rw [dtDot_crossPt_A]; ring
    rw [hwa]
    have htailA := (dt_inactive_tails (pairA p) (crossPt p ja jb t v) (dtIdxSet m (pairA p)) ja
      (by rw [hwa]; linarith)).2
    have htailA' : |∑ j ∈ (dtIdxSet m (pairA p)).erase ja,
        normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v) *
        Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v)) ^ 2)| ≤
        5 / 8789 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have heq : (∑ j ∈ (dtIdxSet m (pairA p)).erase ja,
          |normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v)) ^ 2)|) =
          ∑ j ∈ (dtIdxSet m (pairA p)).erase ja,
          |normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v)| *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v)) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [heq]; exact htailA
    have htailC := dt_third_family_grad_bound p ja jb (dtIdxSet m (pairC p)) ht_abs hv_abs
    have hmain := hstrip (-t) (by linarith [ht.2]) (by linarith [ht.1])
    rw [neg_sq] at hmain
    have h1 := (abs_le.mp htailA').2
    have h2 := (abs_le.mp htailC).1
    linarith
  have hxhi : ∀ v ∈ Set.Icc (-(9 / 50 : ℝ)) (9 / 50),
      ∀ t ∈ Set.Ioo ((9 / 50 : ℝ) - 1 / 100) (9 / 50), deriv (fun u => F (u, v)) t < 0 := by
    intro v hv t ht
    rw [(hdu t v).deriv]
    have ht_abs : |t| ≤ 9 / 50 := abs_le.mpr ⟨by linarith [ht.1], le_of_lt ht.2⟩
    have hv_abs : |v| ≤ 9 / 50 := abs_le.mpr hv
    rw [← Finset.add_sum_erase _ _ hja]
    have hwa : normProj ⟨dtAngle (pairA p), dtOffset (pairA p) ja⟩ (crossPt p ja jb t v) = t := by
      unfold normProj; change dtDot (pairA p) (crossPt p ja jb t v) - dtOffset (pairA p) ja = t
      rw [dtDot_crossPt_A]; ring
    rw [hwa]
    have htailA := (dt_inactive_tails (pairA p) (crossPt p ja jb t v) (dtIdxSet m (pairA p)) ja
      (by rw [hwa]; linarith)).2
    have htailA' : |∑ j ∈ (dtIdxSet m (pairA p)).erase ja,
        normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v) *
        Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v)) ^ 2)| ≤
        5 / 8789 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have heq : (∑ j ∈ (dtIdxSet m (pairA p)).erase ja,
          |normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v)) ^ 2)|) =
          ∑ j ∈ (dtIdxSet m (pairA p)).erase ja,
          |normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v)| *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairA p), dtOffset (pairA p) j⟩ (crossPt p ja jb t v)) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [heq]; exact htailA
    have htailC := dt_third_family_grad_bound p ja jb (dtIdxSet m (pairC p)) ht_abs hv_abs
    have hmain := hstrip t (by linarith [ht.1]) ht.2
    have h1 := (abs_le.mp htailA').1
    have h2 := (abs_le.mp htailC).2
    linarith
  have hylo : ∀ u ∈ Set.Icc (-(9 / 50 : ℝ)) (9 / 50),
      ∀ t ∈ Set.Ioo (-(9 / 50 : ℝ)) (-(9 / 50) + 1 / 100), 0 < deriv (fun v => F (u, v)) t := by
    intro u hu t ht
    rw [(hdv u t).deriv]
    have ht_abs : |t| ≤ 9 / 50 := abs_le.mpr ⟨le_of_lt ht.1, by linarith [ht.2]⟩
    have hu_abs : |u| ≤ 9 / 50 := abs_le.mpr hu
    rw [← Finset.add_sum_erase _ _ hjb]
    have hwb : normProj ⟨dtAngle (pairB p), dtOffset (pairB p) jb⟩ (crossPt p ja jb u t) = t := by
      unfold normProj; change dtDot (pairB p) (crossPt p ja jb u t) - dtOffset (pairB p) jb = t
      rw [dtDot_crossPt_B]; ring
    rw [hwb]
    have htailB := (dt_inactive_tails (pairB p) (crossPt p ja jb u t) (dtIdxSet m (pairB p)) jb
      (by rw [hwb]; linarith)).2
    have htailB' : |∑ j ∈ (dtIdxSet m (pairB p)).erase jb,
        normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t) *
        Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t)) ^ 2)| ≤
        5 / 8789 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have heq : (∑ j ∈ (dtIdxSet m (pairB p)).erase jb,
          |normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t)) ^ 2)|) =
          ∑ j ∈ (dtIdxSet m (pairB p)).erase jb,
          |normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t)| *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t)) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [heq]; exact htailB
    have htailC := dt_third_family_grad_bound p ja jb (dtIdxSet m (pairC p)) hu_abs ht_abs
    have hmain := hstrip (-t) (by linarith [ht.2]) (by linarith [ht.1])
    rw [neg_sq] at hmain
    have h1 := (abs_le.mp htailB').2
    have h2 := (abs_le.mp htailC).1
    linarith
  have hyhi : ∀ u ∈ Set.Icc (-(9 / 50 : ℝ)) (9 / 50),
      ∀ t ∈ Set.Ioo ((9 / 50 : ℝ) - 1 / 100) (9 / 50), deriv (fun v => F (u, v)) t < 0 := by
    intro u hu t ht
    rw [(hdv u t).deriv]
    have ht_abs : |t| ≤ 9 / 50 := abs_le.mpr ⟨by linarith [ht.1], le_of_lt ht.2⟩
    have hu_abs : |u| ≤ 9 / 50 := abs_le.mpr hu
    rw [← Finset.add_sum_erase _ _ hjb]
    have hwb : normProj ⟨dtAngle (pairB p), dtOffset (pairB p) jb⟩ (crossPt p ja jb u t) = t := by
      unfold normProj; change dtDot (pairB p) (crossPt p ja jb u t) - dtOffset (pairB p) jb = t
      rw [dtDot_crossPt_B]; ring
    rw [hwb]
    have htailB := (dt_inactive_tails (pairB p) (crossPt p ja jb u t) (dtIdxSet m (pairB p)) jb
      (by rw [hwb]; linarith)).2
    have htailB' : |∑ j ∈ (dtIdxSet m (pairB p)).erase jb,
        normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t) *
        Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t)) ^ 2)| ≤
        5 / 8789 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have heq : (∑ j ∈ (dtIdxSet m (pairB p)).erase jb,
          |normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t)) ^ 2)|) =
          ∑ j ∈ (dtIdxSet m (pairB p)).erase jb,
          |normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t)| *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle (pairB p), dtOffset (pairB p) j⟩ (crossPt p ja jb u t)) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [heq]; exact htailB
    have htailC := dt_third_family_grad_bound p ja jb (dtIdxSet m (pairC p)) hu_abs ht_abs
    have hmain := hstrip t (by linarith [ht.1]) ht.2
    have h1 := (abs_le.mp htailB').1
    have h2 := (abs_le.mp htailC).2
    linarith
  obtain ⟨⟨u0, v0⟩, ⟨hu0, hv0⟩, hmax⟩ :=
    inward_box_exists_max (b := 9 / 50) (η := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
      hcont hxlo hxhi hylo hyhi
  let p0 : Pt2 := crossPt p ja jb u0 v0
  have hu0_abs : |u0| < 9 / 50 := abs_lt.mpr hu0
  have hv0_abs : |v0| < 9 / 50 := abs_lt.mpr hv0
  let r : ℝ := min ((min (9 / 50 - |u0|) (9 / 50 - |v0|)) / 2) (1 / 25)
  have hr_pos : 0 < r := by
    dsimp only [r]
    apply lt_min _ (by norm_num)
    have h1 : 0 < 9 / 50 - |u0| := by linarith
    have h2 : 0 < 9 / 50 - |v0| := by linarith
    have h3 : 0 < min (9 / 50 - |u0|) (9 / 50 - |v0|) := lt_min h1 h2
    linarith
  have hr_le : r ≤ 1 / 25 := min_le_right _ _
  have hdisk_box : ∀ x ∈ closedDisk p0 r,
      |normProj ⟨dtAngle (pairA p), dtOffset (pairA p) ja⟩ x| ≤ 9 / 50 ∧
      |normProj ⟨dtAngle (pairB p), dtOffset (pairB p) jb⟩ x| ≤ 9 / 50 := by
    intro x hx
    have hdx : Real.sqrt (distSq x p0) ≤ r := by
      have h1 := Real.sqrt_le_sqrt (show distSq x p0 ≤ r ^ 2 from hx)
      rwa [Real.sqrt_sq hr_pos.le] at h1
    have hstepA : |dtDot (pairA p) x - dtDot (pairA p) p0| ≤ r := by
      rw [← dtDot_sub]
      exact (dtDot_abs_le_sqrt (pairA p) (x.1 - p0.1, x.2 - p0.2)).trans hdx
    have hstepB : |dtDot (pairB p) x - dtDot (pairB p) p0| ≤ r := by
      rw [← dtDot_sub]
      exact (dtDot_abs_le_sqrt (pairB p) (x.1 - p0.1, x.2 - p0.2)).trans hdx
    have hrA : r ≤ (9 / 50 - |u0|) / 2 := (min_le_left _ _).trans (by
      have := min_le_left (9 / 50 - |u0|) (9 / 50 - |v0|); linarith)
    have hrB : r ≤ (9 / 50 - |v0|) / 2 := (min_le_left _ _).trans (by
      have := min_le_right (9 / 50 - |u0|) (9 / 50 - |v0|); linarith)
    constructor
    · unfold normProj
      change |dtDot (pairA p) x - dtOffset (pairA p) ja| ≤ 9 / 50
      have h0 : dtDot (pairA p) p0 = dtOffset (pairA p) ja + u0 := dtDot_crossPt_A p ja jb u0 v0
      have htri : |dtDot (pairA p) x - dtOffset (pairA p) ja| ≤ |dtDot (pairA p) x - dtDot (pairA p) p0| + |u0| := by
        have : dtDot (pairA p) x - dtOffset (pairA p) ja = (dtDot (pairA p) x - dtDot (pairA p) p0) + u0 := by linarith
        rw [this]; exact abs_add_le _ _
      linarith
    · unfold normProj
      change |dtDot (pairB p) x - dtOffset (pairB p) jb| ≤ 9 / 50
      have h0 : dtDot (pairB p) p0 = dtOffset (pairB p) jb + v0 := dtDot_crossPt_B p ja jb u0 v0
      have htri : |dtDot (pairB p) x - dtOffset (pairB p) jb| ≤ |dtDot (pairB p) x - dtDot (pairB p) p0| + |v0| := by
        have : dtDot (pairB p) x - dtOffset (pairB p) jb = (dtDot (pairB p) x - dtDot (pairB p) p0) + v0 := by linarith
        rw [this]; exact abs_add_le _ _
      linarith
  have hhess : ∀ x ∈ closedDisk p0 r, ∀ h : Pt2,
      (∑ i : Fin (3 * m), ((normProj (dtSlabs m hm i) x) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (dtSlabs m hm i) x) ^ 2) *
        (Real.cos (dtSlabs m hm i).angle * h.1 + Real.sin (dtSlabs m hm i).angle * h.2) ^ 2) ≤
        -(7 / 2000 : ℝ) * (h.1 ^ 2 + h.2 ^ 2) := by
    intro x hx h
    exact dt_cross_hessian m hm p hja hjb (hdisk_box x hx).1 (hdisk_box x hx).2 h
  have hconc : IsStronglyConcaveOn (slabDensity (dtSlabs m hm)) (closedDisk p0 r) (7 / 2000) := by
    refine slab_strongly_concave_of_seg_deriv2_bound (dtSlabs m hm) p0 (by norm_num) ?_
    intro x y hx hy t ht
    have hz := seg_mem_closedDisk hx hy ht.1.le ht.2.le
    have hh := hhess (segPt x y t) hz (y.1 - x.1, y.2 - x.2)
    have hds : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 = distSq x y := by unfold distSq; ring
    rw [hds] at hh
    exact hh
  have hbdy : ∀ y : Pt2, distSq y p0 = r ^ 2 →
      slabDensity (dtSlabs m hm) y < slabDensity (dtSlabs m hm) p0 := by
    intro y hy
    have hy_mem : y ∈ closedDisk p0 r := le_of_eq hy
    let mid : Pt2 := ((1 - (1 / 2 : ℝ)) * p0.1 + (1 / 2 : ℝ) * y.1,
      (1 - (1 / 2 : ℝ)) * p0.2 + (1 / 2 : ℝ) * y.2)
    have hmid_mem : mid ∈ closedDisk p0 r :=
      seg_mem_closedDisk (center_mem_closedDisk p0 r) hy_mem (by norm_num) (by norm_num)
    have hmid_le : slabDensity (dtSlabs m hm) mid ≤ slabDensity (dtSlabs m hm) p0 := by
      have hbox := hdisk_box mid hmid_mem
      have hmem : (dtDot (pairA p) mid - dtOffset (pairA p) ja,
          dtDot (pairB p) mid - dtOffset (pairB p) jb) ∈
          Set.Icc (-(9 / 50 : ℝ)) (9 / 50) ×ˢ Set.Icc (-(9 / 50 : ℝ)) (9 / 50) :=
        ⟨abs_le.mp hbox.1, abs_le.mp hbox.2⟩
      have hm_le : F (dtDot (pairA p) mid - dtOffset (pairA p) ja,
          dtDot (pairB p) mid - dtOffset (pairB p) jb) ≤ F (u0, v0) := hmax hmem
      dsimp only [F] at hm_le
      rwa [crossPt_eq_of_dtDot] at hm_le
    have hsc := hconc.2 p0 (center_mem_closedDisk p0 r) y hy_mem (1 / 2) (by norm_num) (by norm_num)
    have hdist : distSq p0 y = r ^ 2 := by rw [distSq_comm]; exact hy
    rw [hdist] at hsc
    change slabDensity (dtSlabs m hm) mid ≥ _ at hsc
    nlinarith [sq_pos_of_pos hr_pos]
  refine ⟨p0, r, hr_pos, hr_le, ?_, ?_, hhess, hbdy⟩
  · dsimp only [p0]; rw [dtDot_crossPt_A]; simpa using hu0_abs
  · dsimp only [p0]; rw [dtDot_crossPt_B]; simpa using hv0_abs

/-! ### Part 2: Triangle Centers (`(upTri m).card + (dnTri m).card` core modes) -/

/-- Triangle center certificate for `(j0, j1, j2)` with `j0 ∈ fam01Idx m`, `j1 ∈ fam01Idx m`,
`j2 ∈ fam2Idx m`, and `s ∈ {-9/10, 9/10}` satisfying `dtOffset 0 j0 + dtOffset 1 j1 + dtOffset 2 j2 + 3 * s = 0`. -/
private lemma dt_tri_mode_cert (m : ℕ) (hm : 0 < m) {j0 j1 j2 : ℤ} {s : ℝ}
    (hj0 : j0 ∈ dtIdxSet m 0) (hj1 : j1 ∈ dtIdxSet m 1) (hj2 : j2 ∈ dtIdxSet m 2)
    (hs_abs : |s| = 9 / 10)
    (hbal : dtOffset 0 j0 + dtOffset 1 j1 + dtOffset 2 j2 + 3 * s = 0) :
    let p0 : Pt2 := crossPt 0 j0 j1 s s
    (∀ x ∈ closedDisk p0 (1 / 25), ∀ h : Pt2,
      (∑ i : Fin (3 * m), ((normProj (dtSlabs m hm i) x) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (dtSlabs m hm i) x) ^ 2) *
        (Real.cos (dtSlabs m hm i).angle * h.1 + Real.sin (dtSlabs m hm i).angle * h.2) ^ 2) ≤
        -(9 / 100 : ℝ) * (h.1 ^ 2 + h.2 ^ 2)) ∧
    (∀ y : Pt2, distSq y p0 = (1 / 25 : ℝ) ^ 2 →
      slabDensity (dtSlabs m hm) y < slabDensity (dtSlabs m hm) p0) := by
  intro p0
  have hp0_res : normProj ⟨dtAngle 0, dtOffset 0 j0⟩ p0 = s ∧
      normProj ⟨dtAngle 1, dtOffset 1 j1⟩ p0 = s ∧
      normProj ⟨dtAngle 2, dtOffset 2 j2⟩ p0 = s := by
    refine ⟨?_, ?_, ?_⟩
    · unfold normProj; change dtDot 0 (crossPt 0 j0 j1 s s) - dtOffset 0 j0 = s
      have := dtDot_crossPt_A 0 j0 j1 s s; simp [pairA] at this; linarith
    · unfold normProj; change dtDot 1 (crossPt 0 j0 j1 s s) - dtOffset 1 j1 = s
      have := dtDot_crossPt_B 0 j0 j1 s s; simp [pairB] at this; linarith
    · unfold normProj; change dtDot 2 (crossPt 0 j0 j1 s s) - dtOffset 2 j2 = s
      have := dtDot_crossPt_C 0 j0 j1 s s; simp [pairA, pairB, pairC] at this; linarith
  have hhess : ∀ x ∈ closedDisk p0 (1 / 25), ∀ h : Pt2,
      (∑ i : Fin (3 * m), ((normProj (dtSlabs m hm i) x) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (dtSlabs m hm i) x) ^ 2) *
        (Real.cos (dtSlabs m hm i).angle * h.1 + Real.sin (dtSlabs m hm i).angle * h.2) ^ 2) ≤
        -(9 / 100 : ℝ) * (h.1 ^ 2 + h.2 ^ 2) := by
    intro x hx h
    have hdx : Real.sqrt (distSq x p0) ≤ 1 / 25 := by
      have h1 := Real.sqrt_le_sqrt (show distSq x p0 ≤ (1 / 25 : ℝ) ^ 2 from hx)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 25)] at h1
    have hfam : ∀ (c : Fin 3) (jc : ℤ), jc ∈ dtIdxSet m c →
        normProj ⟨dtAngle c, dtOffset c jc⟩ p0 = s →
        (∑ j ∈ dtIdxSet m c, ((normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) ≤ -(61 / 1000 : ℝ) := by
      intro c jc hjc hres
      have huc : |normProj ⟨dtAngle c, dtOffset c jc⟩ x| ≤ 47 / 50 := by
        have hstep : |dtDot c x - dtDot c p0| ≤ 1 / 25 := by
          rw [← dtDot_sub]
          exact (dtDot_abs_le_sqrt c (x.1 - p0.1, x.2 - p0.2)).trans hdx
        have heq : normProj ⟨dtAngle c, dtOffset c jc⟩ x = (dtDot c x - dtDot c p0) + s := by
          unfold normProj at hres ⊢
          change dtDot c x - dtOffset c jc = _
          change dtDot c p0 - dtOffset c jc = s at hres
          linarith
        rw [heq]
        have := abs_add_le (dtDot c x - dtDot c p0) s
        linarith
      rw [← Finset.add_sum_erase _ _ hjc]
      have hact := dt_psi_le_of_abs_le (M := 47 / 50) (by norm_num) (by norm_num) huc
      have htail := (dt_inactive_tails c x (dtIdxSet m c) jc (by linarith)).1
      have hsum_le : (∑ j ∈ (dtIdxSet m c).erase jc, ((normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) ≤
          ∑ j ∈ (dtIdxSet m c).erase jc, (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have he := (Real.exp_pos (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)).le
        nlinarith
      linarith
    rw [sum_dtSlabs m hm (fun s => ((normProj s x) ^ 2 - 1) *
      Real.exp (-(1 / 2 : ℝ) * (normProj s x) ^ 2) *
      (Real.cos s.angle * h.1 + Real.sin s.angle * h.2) ^ 2)]
    rw [Fin.sum_univ_three]
    have hpull : ∀ c : Fin 3,
        (∑ j ∈ dtIdxSet m c, ((normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2) *
          (dtDot c h) ^ 2) =
        (∑ j ∈ dtIdxSet m c, ((normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ x) ^ 2)) * (dtDot c h) ^ 2 := by
      intro c; rw [← Finset.sum_mul]
    change (∑ j ∈ dtIdxSet m 0, _ * (dtDot 0 h) ^ 2) +
      (∑ j ∈ dtIdxSet m 1, _ * (dtDot 1 h) ^ 2) +
      (∑ j ∈ dtIdxSet m 2, _ * (dtDot 2 h) ^ 2) ≤ _
    rw [hpull, hpull, hpull]
    have h0 := hfam 0 j0 hj0 hp0_res.1
    have h1 := hfam 1 j1 hj1 hp0_res.2.1
    have h2 := hfam 2 j2 hj2 hp0_res.2.2
    have hstep1 := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right h0 (sq_nonneg (dtDot 0 h)))
      (mul_le_mul_of_nonneg_right h1 (sq_nonneg (dtDot 1 h))))
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg (dtDot 2 h)))
    have hsq := dtDot_sq_sum h
    nlinarith [sq_nonneg h.1, sq_nonneg h.2]
  refine ⟨hhess, ?_⟩
  refine slab_boundary_drop_of_psi_bound (dtSlabs m hm) p0 (r := 1 / 25) (c := 9 / 100) (G := 15 / 8789)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · intro x y hx _
    have hh := hhess x hx (y.1 - x.1, y.2 - x.2)
    have hds : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 = distSq x y := by unfold distSq; ring
    rw [hds] at hh
    exact hh
  · intro y _
    let term : Slab2D → ℝ := fun sl => normProj sl p0 * Real.exp (-(1 / 2 : ℝ) * (normProj sl p0) ^ 2) *
      dirProj sl p0 y
    change |∑ i : Fin (3 * m), term (dtSlabs m hm i)| ≤ _
    rw [sum_dtSlabs m hm term, Fin.sum_univ_three]
    rw [← Finset.add_sum_erase _ _ hj0, ← Finset.add_sum_erase _ _ hj1, ← Finset.add_sum_erase _ _ hj2]
    have hact_zero : term ⟨dtAngle 0, dtOffset 0 j0⟩ + term ⟨dtAngle 1, dtOffset 1 j1⟩ +
        term ⟨dtAngle 2, dtOffset 2 j2⟩ = 0 := by
      dsimp only [term]
      rw [hp0_res.1, hp0_res.2.1, hp0_res.2.2]
      have hd : dirProj ⟨dtAngle 0, dtOffset 0 j0⟩ p0 y + dirProj ⟨dtAngle 1, dtOffset 1 j1⟩ p0 y +
          dirProj ⟨dtAngle 2, dtOffset 2 j2⟩ p0 y = 0 := by
        unfold dirProj
        exact dtDot_sum_zero (y.1 - p0.1, y.2 - p0.2)
      linear_combination (s * Real.exp (-(1 / 2 : ℝ) * s ^ 2)) * hd
    have hrem_eq :
        (term ⟨dtAngle 0, dtOffset 0 j0⟩ + ∑ j ∈ (dtIdxSet m 0).erase j0, term ⟨dtAngle 0, dtOffset 0 j⟩) +
        (term ⟨dtAngle 1, dtOffset 1 j1⟩ + ∑ j ∈ (dtIdxSet m 1).erase j1, term ⟨dtAngle 1, dtOffset 1 j⟩) +
        (term ⟨dtAngle 2, dtOffset 2 j2⟩ + ∑ j ∈ (dtIdxSet m 2).erase j2, term ⟨dtAngle 2, dtOffset 2 j⟩) =
        (∑ j ∈ (dtIdxSet m 0).erase j0, term ⟨dtAngle 0, dtOffset 0 j⟩) +
        (∑ j ∈ (dtIdxSet m 1).erase j1, term ⟨dtAngle 1, dtOffset 1 j⟩) +
        (∑ j ∈ (dtIdxSet m 2).erase j2, term ⟨dtAngle 2, dtOffset 2 j⟩) := by
      linarith
    rw [hrem_eq]
    have htail_fam : ∀ (c : Fin 3) (jc : ℤ), normProj ⟨dtAngle c, dtOffset c jc⟩ p0 = s →
        |∑ j ∈ (dtIdxSet m c).erase jc, term ⟨dtAngle c, dtOffset c j⟩| ≤
          (5 / 8789 : ℝ) * Real.sqrt (distSq y p0) := by
      intro c jc hres
      have hdir_le : |dtDot c (y.1 - p0.1, y.2 - p0.2)| ≤ Real.sqrt (distSq y p0) :=
        dtDot_abs_le_sqrt c (y.1 - p0.1, y.2 - p0.2)
      have htail := (dt_inactive_tails c p0 (dtIdxSet m c) jc (by rw [hres, hs_abs]; norm_num)).2
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : (∑ j ∈ (dtIdxSet m c).erase jc, |term ⟨dtAngle c, dtOffset c j⟩|) ≤
          (∑ j ∈ (dtIdxSet m c).erase jc,
            |normProj ⟨dtAngle c, dtOffset c j⟩ p0| *
            Real.exp (-(1 / 2 : ℝ) * (normProj ⟨dtAngle c, dtOffset c j⟩ p0) ^ 2)) *
            Real.sqrt (distSq y p0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [term]
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left hdir_le (by positivity)
      exact hle.trans (mul_le_mul_of_nonneg_right htail (Real.sqrt_nonneg _))
    have ht0 := htail_fam 0 j0 hp0_res.1
    have ht1 := htail_fam 1 j1 hp0_res.2.1
    have ht2 := htail_fam 2 j2 hp0_res.2.2
    have htri1 := abs_add_le
      ((∑ j ∈ (dtIdxSet m 0).erase j0, term ⟨dtAngle 0, dtOffset 0 j⟩) +
       (∑ j ∈ (dtIdxSet m 1).erase j1, term ⟨dtAngle 1, dtOffset 1 j⟩))
      (∑ j ∈ (dtIdxSet m 2).erase j2, term ⟨dtAngle 2, dtOffset 2 j⟩)
    have htri2 := abs_add_le
      (∑ j ∈ (dtIdxSet m 0).erase j0, term ⟨dtAngle 0, dtOffset 0 j⟩)
      (∑ j ∈ (dtIdxSet m 1).erase j1, term ⟨dtAngle 1, dtOffset 1 j⟩)
    linarith

/-! ### Part 3: Assembly, Disjointness, and Boundedness -/

/-- Helper: if `|dtDot c x - dtDot c y| ≥ 1/5` for some `c : Fin 3`, then `4/625 < distSq x y`. -/
private lemma distSq_gt_of_dtDot_sep {x y : Pt2} {c : Fin 3}
    (hsep : (1 / 5 : ℝ) ≤ |dtDot c x - dtDot c y|) :
    (4 / 625 : ℝ) < distSq x y := by
  rw [distSq_eq_dtDot]
  have hsq : (1 / 25 : ℝ) ≤ (dtDot c x - dtDot c y) ^ 2 := by
    have h1 : (1 / 5 : ℝ) ^ 2 ≤ (dtDot c x - dtDot c y) ^ 2 := by
      rw [← sq_abs (dtDot c x - dtDot c y)]
      nlinarith
    linarith
  fin_cases c
  · change (1 / 25 : ℝ) ≤ (dtDot 0 x - dtDot 0 y) ^ 2 at hsq
    nlinarith [sq_nonneg (dtDot 1 x - dtDot 1 y), sq_nonneg (dtDot 2 x - dtDot 2 y)]
  · change (1 / 25 : ℝ) ≤ (dtDot 1 x - dtDot 1 y) ^ 2 at hsq
    nlinarith [sq_nonneg (dtDot 0 x - dtDot 0 y), sq_nonneg (dtDot 2 x - dtDot 2 y)]
  · change (1 / 25 : ℝ) ≤ (dtDot 2 x - dtDot 2 y) ^ 2 at hsq
    nlinarith [sq_nonneg (dtDot 0 x - dtDot 0 y), sq_nonneg (dtDot 1 x - dtDot 1 y)]

/-- Distance from a cross-family center `x` to any offset of the third family `pairC p` is `≥ 117/50`. -/
private lemma dt_cross_third_sep (p : Fin 3) (ja jb jc : ℤ) {x : Pt2}
    (hu : |dtDot (pairA p) x - dtOffset (pairA p) ja| < 9 / 50)
    (hv : |dtDot (pairB p) x - dtOffset (pairB p) jb| < 9 / 50) :
    (117 / 50 : ℝ) ≤ |dtDot (pairC p) x - dtOffset (pairC p) jc| := by
  have hsum0 : dtDot (pairA p) x + dtDot (pairB p) x + dtDot (pairC p) x = 0 := by
    have h1 := sum_fin3_pair p (fun c => dtDot c x)
    rw [Fin.sum_univ_three] at h1
    linarith [dtDot_sum_zero x]
  have hoff := dtOffset_sum_triple p ja jb jc
  set u := dtDot (pairA p) x - dtOffset (pairA p) ja
  set v := dtDot (pairB p) x - dtOffset (pairB p) jb
  have hC : dtDot (pairC p) x - dtOffset (pairC p) jc =
      -((27 / 5 : ℝ) * ((ja + jb + jc : ℤ) : ℝ) + 27 / 10 + u + v) := by
    linarith
  rw [hC, abs_neg]
  have huv_lt : |u + v| < 9 / 25 := lt_of_le_of_lt (abs_add_le u v) (by linarith)
  have huv := abs_le.mp huv_lt.le
  rcases le_or_gt (0 : ℤ) (ja + jb + jc) with hge | hlt
  · have hge' : (0 : ℝ) ≤ ((ja + jb + jc : ℤ) : ℝ) := by exact_mod_cast hge
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hle : ja + jb + jc ≤ -1 := by omega
    have hle' : ((ja + jb + jc : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
    rw [abs_of_neg (by linarith)]
    linarith

end GmmModes

/-- Unfanned exact-120° core mode certificate for all `m : ℕ` with `0 < m`.
Returns `3 * m^2 + ((upTri m).card + (dnTri m).card)` pairwise disjoint closed disks
in a bounded region, with strict negative Hessian (`hhess0`) and strict boundary drop (`hbdy0`)
matching the exact hypotheses of `double_triangle_fan_persistence`. -/
theorem double_triangle_core_certificates (m : ℕ) (hm : 0 < m) :
    ∃ (p : Fin (GmmModes.dtCoreCount m) → GmmModes.Pt2)
      (r c : Fin (GmmModes.dtCoreCount m) → ℝ)
      (R_core : ℝ),
      0 ≤ R_core ∧
      (∀ j, 0 < r j) ∧
      (∀ j, 0 < c j) ∧
      (∀ j, GmmModes.distSq (p j) (0, 0) ≤ R_core ^ 2) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → (r j₁ + r j₂) ^ 2 < GmmModes.distSq (p j₁) (p j₂)) ∧
      (∀ j, ∀ x ∈ GmmModes.closedDisk (p j) (r j), ∀ h : GmmModes.Pt2,
        (∑ i : Fin (3 * m), ((GmmModes.normProj (GmmModes.dtSlabs m hm i) x) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (GmmModes.normProj (GmmModes.dtSlabs m hm i) x) ^ 2) *
          (Real.cos (GmmModes.dtSlabs m hm i).angle * h.1 +
            Real.sin (GmmModes.dtSlabs m hm i).angle * h.2) ^ 2) ≤
          -(c j) * (h.1 ^ 2 + h.2 ^ 2)) ∧
      (∀ j, ∀ y : GmmModes.Pt2, GmmModes.distSq y (p j) = (r j) ^ 2 →
        GmmModes.slabDensity (GmmModes.dtSlabs m hm) y <
          GmmModes.slabDensity (GmmModes.dtSlabs m hm) (p j)) := by
  have hcard_cross : 3 * m ^ 2 = 3 * (m * m) := by ring
  let eCross : Fin (3 * m ^ 2) ≃ Fin 3 × (Fin m × Fin m) :=
    (finCongr hcard_cross).trans (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm))
  have hcross_ex : ∀ idx : Fin (3 * m ^ 2),
      let q := eCross idx
      let ja := dtIdx m hm (pairA q.1) q.2.1
      let jb := dtIdx m hm (pairB q.1) q.2.2
      ∃ (p0 : Pt2) (r0 : ℝ), 0 < r0 ∧ r0 ≤ 1 / 25 ∧
        |dtDot (pairA q.1) p0 - dtOffset (pairA q.1) ja| < 9 / 50 ∧
        |dtDot (pairB q.1) p0 - dtOffset (pairB q.1) jb| < 9 / 50 ∧
        (∀ x ∈ closedDisk p0 r0, ∀ h : Pt2,
          (∑ i : Fin (3 * m), ((normProj (dtSlabs m hm i) x) ^ 2 - 1) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (dtSlabs m hm i) x) ^ 2) *
            (Real.cos (dtSlabs m hm i).angle * h.1 + Real.sin (dtSlabs m hm i).angle * h.2) ^ 2) ≤
            -(7 / 2000 : ℝ) * (h.1 ^ 2 + h.2 ^ 2)) ∧
        (∀ y : Pt2, distSq y p0 = r0 ^ 2 →
          slabDensity (dtSlabs m hm) y < slabDensity (dtSlabs m hm) p0) := by
    intro idx
    exact dt_cross_mode_cert m hm (eCross idx).1
      (dtIdxEquiv m hm (pairA (eCross idx).1) (eCross idx).2.1).2
      (dtIdxEquiv m hm (pairB (eCross idx).1) (eCross idx).2.2).2
  choose pCross rCross hrCross_pos hrCross_le hCrossA hCrossB hCrossHess hCrossBdy using hcross_ex
  let eUp : Fin (upTri m).card ≃ upTri m := (upTri m).equivFin.symm
  let eDn : Fin (dnTri m).card ≃ dnTri m := (dnTri m).equivFin.symm
  let pUp : Fin (upTri m).card → Pt2 := fun k => crossPt 0 (eUp k).1.1 (eUp k).1.2 (-(9 / 10)) (-(9 / 10))
  let pDn : Fin (dnTri m).card → Pt2 := fun k => crossPt 0 (eDn k).1.1 (eDn k).1.2 (9 / 10) (9 / 10)
  have hUpCert : ∀ k : Fin (upTri m).card,
      (∀ x ∈ closedDisk (pUp k) (1 / 25), ∀ h : Pt2,
        (∑ i : Fin (3 * m), ((normProj (dtSlabs m hm i) x) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (dtSlabs m hm i) x) ^ 2) *
          (Real.cos (dtSlabs m hm i).angle * h.1 + Real.sin (dtSlabs m hm i).angle * h.2) ^ 2) ≤
          -(9 / 100 : ℝ) * (h.1 ^ 2 + h.2 ^ 2)) ∧
      (∀ y : Pt2, distSq y (pUp k) = (1 / 25 : ℝ) ^ 2 →
        slabDensity (dtSlabs m hm) y < slabDensity (dtSlabs m hm) (pUp k)) := by
    intro k
    have hk := (eUp k).2
    unfold upTri at hk
    simp only [Finset.mem_filter, Finset.mem_product] at hk
    refine dt_tri_mode_cert m hm hk.1.1 hk.1.2 hk.2 (by norm_num) ?_
    change dtOffset (pairA 0) (eUp k).1.1 + dtOffset (pairB 0) (eUp k).1.2 +
      dtOffset (pairC 0) (-((eUp k).1.1 + (eUp k).1.2)) + 3 * (-(9 / 10 : ℝ)) = 0
    rw [dtOffset_sum_triple 0]
    have h0 : (eUp k).1.1 + (eUp k).1.2 + (-((eUp k).1.1 + (eUp k).1.2)) = 0 := by omega
    rw [h0]
    norm_num
  have hDnCert : ∀ k : Fin (dnTri m).card,
      (∀ x ∈ closedDisk (pDn k) (1 / 25), ∀ h : Pt2,
        (∑ i : Fin (3 * m), ((normProj (dtSlabs m hm i) x) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (dtSlabs m hm i) x) ^ 2) *
          (Real.cos (dtSlabs m hm i).angle * h.1 + Real.sin (dtSlabs m hm i).angle * h.2) ^ 2) ≤
          -(9 / 100 : ℝ) * (h.1 ^ 2 + h.2 ^ 2)) ∧
      (∀ y : Pt2, distSq y (pDn k) = (1 / 25 : ℝ) ^ 2 →
        slabDensity (dtSlabs m hm) y < slabDensity (dtSlabs m hm) (pDn k)) := by
    intro k
    have hk := (eDn k).2
    unfold dnTri at hk
    simp only [Finset.mem_filter, Finset.mem_product] at hk
    refine dt_tri_mode_cert m hm hk.1.1 hk.1.2 hk.2 (by norm_num) ?_
    change dtOffset (pairA 0) (eDn k).1.1 + dtOffset (pairB 0) (eDn k).1.2 +
      dtOffset (pairC 0) (-((eDn k).1.1 + (eDn k).1.2) - 1) + 3 * (9 / 10 : ℝ) = 0
    rw [dtOffset_sum_triple 0]
    have h0 : (eDn k).1.1 + (eDn k).1.2 + (-((eDn k).1.1 + (eDn k).1.2) - 1) = -1 := by omega
    rw [h0]
    norm_num
  let p : Fin (dtCoreCount m) → Pt2 :=
    Fin.addCases pCross (Fin.addCases pUp pDn)
  let r : Fin (dtCoreCount m) → ℝ :=
    Fin.addCases rCross (Fin.addCases (fun _ => 1 / 25) (fun _ => 1 / 25))
  let c : Fin (dtCoreCount m) → ℝ :=
    Fin.addCases (fun _ => 7 / 2000) (Fin.addCases (fun _ => 9 / 100) (fun _ => 9 / 100))
  let R_core : ℝ := 1 + ∑ j : Fin (dtCoreCount m), distSq (p j) (0, 0)
  have hR_nonneg : 0 ≤ R_core := by
    dsimp only [R_core]
    have hsum : 0 ≤ ∑ j : Fin (dtCoreCount m), distSq (p j) (0, 0) :=
      Finset.sum_nonneg fun j _ => distSq_nonneg (p j) (0, 0)
    linarith
  have hR_bound : ∀ j : Fin (dtCoreCount m), distSq (p j) (0, 0) ≤ R_core ^ 2 := by
    intro j
    have hj : distSq (p j) (0, 0) ≤ ∑ k : Fin (dtCoreCount m), distSq (p k) (0, 0) :=
      Finset.single_le_sum (fun k _ => distSq_nonneg (p k) (0, 0)) (Finset.mem_univ j)
    have hsum : 0 ≤ ∑ k : Fin (dtCoreCount m), distSq (p k) (0, 0) :=
      Finset.sum_nonneg fun k _ => distSq_nonneg (p k) (0, 0)
    dsimp only [R_core]
    nlinarith
  have hr_pos : ∀ j, 0 < r j := by
    intro j
    refine Fin.addCases (fun k => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) j
    · simpa [r] using hrCross_pos k
    · simp only [r, Fin.addCases_right, Fin.addCases_left]; norm_num
    · simp only [r, Fin.addCases_right]; norm_num
  have hr_le : ∀ j, r j ≤ 1 / 25 := by
    intro j
    refine Fin.addCases (fun k => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) j
    · simpa [r] using hrCross_le k
    · simp only [r, Fin.addCases_right, Fin.addCases_left]; norm_num
    · simp only [r, Fin.addCases_right]; norm_num
  have hc_pos : ∀ j, 0 < c j := by
    intro j
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) j
    · simp only [c, Fin.addCases_left]; norm_num
    · simp only [c, Fin.addCases_right, Fin.addCases_left]; norm_num
    · simp only [c, Fin.addCases_right]; norm_num
  have hhess : ∀ j, ∀ x ∈ closedDisk (p j) (r j), ∀ h : Pt2,
      (∑ i : Fin (3 * m), ((normProj (dtSlabs m hm i) x) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (dtSlabs m hm i) x) ^ 2) *
        (Real.cos (dtSlabs m hm i).angle * h.1 + Real.sin (dtSlabs m hm i).angle * h.2) ^ 2) ≤
        -(c j) * (h.1 ^ 2 + h.2 ^ 2) := by
    intro j
    refine Fin.addCases (fun k => ?_) (Fin.addCases (fun k => ?_) (fun k => ?_)) j
    · simpa [p, r, c] using hCrossHess k
    · simpa [p, r, c] using (hUpCert k).1
    · simpa [p, r, c] using (hDnCert k).1
  have hbdy : ∀ j, ∀ y : Pt2, distSq y (p j) = (r j) ^ 2 →
      slabDensity (dtSlabs m hm) y < slabDensity (dtSlabs m hm) (p j) := by
    intro j
    refine Fin.addCases (fun k => ?_) (Fin.addCases (fun k => ?_) (fun k => ?_)) j
    · simpa [p, r] using hCrossBdy k
    · simpa [p, r] using (hUpCert k).2
    · simpa [p, r] using (hDnCert k).2
  have hdisj : ∀ j₁ j₂ : Fin (dtCoreCount m), j₁ ≠ j₂ → (r j₁ + r j₂) ^ 2 < distSq (p j₁) (p j₂) := by
    have hCross_Cross : ∀ k₁ k₂ : Fin (3 * m ^ 2), k₁ ≠ k₂ → (4 / 625 : ℝ) < distSq (pCross k₁) (pCross k₂) := by
      intro k₁ k₂ hne
      have hqne : eCross k₁ ≠ eCross k₂ := fun h => hne (eCross.injective h)
      by_cases hp : (eCross k₁).1 = (eCross k₂).1
      · have hidx_ne : (eCross k₁).2 ≠ (eCross k₂).2 := fun h => hqne (Prod.ext hp h)
        rcases ne_or_eq (eCross k₁).2.1 (eCross k₂).2.1 with hA_ne | hA_eq
        · have hjne : dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1 ≠
              dtIdx m hm (pairA (eCross k₁).1) (eCross k₂).2.1 := by
            intro h
            apply hA_ne
            exact (dtIdxEquiv m hm (pairA (eCross k₁).1)).injective (Subtype.ext h)
          have h1 := hCrossA k₁
          have h2 := hCrossA k₂
          rw [← hp] at h2
          have hsep : (1 / 5 : ℝ) ≤ |dtDot (pairA (eCross k₁).1) (pCross k₁) -
              dtDot (pairA (eCross k₁).1) (pCross k₂)| := by
            have hdiff : |(dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1) -
                dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₂).2.1))| ≥ 27 / 5 := by
              unfold dtOffset
              have hsub : (27 / 5 : ℝ) * (dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1 : ℝ) +
                  (if pairA (eCross k₁).1 = 2 then (27 / 10 : ℝ) else 0) -
                  ((27 / 5 : ℝ) * (dtIdx m hm (pairA (eCross k₁).1) (eCross k₂).2.1 : ℝ) +
                  (if pairA (eCross k₁).1 = 2 then (27 / 10 : ℝ) else 0)) =
                  (27 / 5 : ℝ) * ((dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1 -
                    dtIdx m hm (pairA (eCross k₁).1) (eCross k₂).2.1 : ℤ) : ℝ) := by push_cast; ring
              rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 5)]
              have h1z := one_le_abs_int_cast (sub_ne_zero.mpr hjne)
              linarith
            have htri := abs_add_le
              (dtDot (pairA (eCross k₁).1) (pCross k₁) - dtDot (pairA (eCross k₁).1) (pCross k₂))
              ((dtDot (pairA (eCross k₁).1) (pCross k₂) - dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₂).2.1)) -
               (dtDot (pairA (eCross k₁).1) (pCross k₁) - dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1)))
            have hsum_eq : (dtDot (pairA (eCross k₁).1) (pCross k₁) - dtDot (pairA (eCross k₁).1) (pCross k₂)) +
              ((dtDot (pairA (eCross k₁).1) (pCross k₂) - dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₂).2.1)) -
               (dtDot (pairA (eCross k₁).1) (pCross k₁) - dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1))) =
              dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1) -
              dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₂).2.1) := by ring
            rw [hsum_eq] at htri
            have hsub2 := abs_sub_le
              (dtDot (pairA (eCross k₁).1) (pCross k₂) - dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₂).2.1)) 0
              (dtDot (pairA (eCross k₁).1) (pCross k₁) - dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1))
            simp only [sub_zero, zero_sub, abs_neg] at hsub2
            linarith
          exact distSq_gt_of_dtDot_sep hsep
        · have hB_ne : (eCross k₁).2.2 ≠ (eCross k₂).2.2 := fun h => hidx_ne (Prod.ext hA_eq h)
          have hjne : dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2 ≠
              dtIdx m hm (pairB (eCross k₁).1) (eCross k₂).2.2 := by
            intro h
            apply hB_ne
            exact (dtIdxEquiv m hm (pairB (eCross k₁).1)).injective (Subtype.ext h)
          have h1 := hCrossB k₁
          have h2 := hCrossB k₂
          rw [← hp] at h2
          have hsep : (1 / 5 : ℝ) ≤ |dtDot (pairB (eCross k₁).1) (pCross k₁) -
              dtDot (pairB (eCross k₁).1) (pCross k₂)| := by
            have hdiff : |(dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2) -
                dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₂).2.2))| ≥ 27 / 5 := by
              unfold dtOffset
              have hsub : (27 / 5 : ℝ) * (dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2 : ℝ) +
                  (if pairB (eCross k₁).1 = 2 then (27 / 10 : ℝ) else 0) -
                  ((27 / 5 : ℝ) * (dtIdx m hm (pairB (eCross k₁).1) (eCross k₂).2.2 : ℝ) +
                  (if pairB (eCross k₁).1 = 2 then (27 / 10 : ℝ) else 0)) =
                  (27 / 5 : ℝ) * ((dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2 -
                    dtIdx m hm (pairB (eCross k₁).1) (eCross k₂).2.2 : ℤ) : ℝ) := by push_cast; ring
              rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 5)]
              have h1z := one_le_abs_int_cast (sub_ne_zero.mpr hjne)
              linarith
            have htri := abs_add_le
              (dtDot (pairB (eCross k₁).1) (pCross k₁) - dtDot (pairB (eCross k₁).1) (pCross k₂))
              ((dtDot (pairB (eCross k₁).1) (pCross k₂) - dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₂).2.2)) -
               (dtDot (pairB (eCross k₁).1) (pCross k₁) - dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2)))
            have hsum_eq : (dtDot (pairB (eCross k₁).1) (pCross k₁) - dtDot (pairB (eCross k₁).1) (pCross k₂)) +
              ((dtDot (pairB (eCross k₁).1) (pCross k₂) - dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₂).2.2)) -
               (dtDot (pairB (eCross k₁).1) (pCross k₁) - dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2))) =
              dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2) -
              dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₂).2.2) := by ring
            rw [hsum_eq] at htri
            have hsub2 := abs_sub_le
              (dtDot (pairB (eCross k₁).1) (pCross k₂) - dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₂).2.2)) 0
              (dtDot (pairB (eCross k₁).1) (pCross k₁) - dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2))
            simp only [sub_zero, zero_sub, abs_neg] at hsub2
            linarith
          exact distSq_gt_of_dtDot_sep hsep
      · have hC_in := pairC_eq_pairA_or_pairB (eCross k₁).1 (eCross k₂).1 hp
        rcases hC_in with hCA | hCB
        · have h1 := hCrossA k₁
          have h2 := dt_cross_third_sep (eCross k₂).1
            (dtIdx m hm (pairA (eCross k₂).1) (eCross k₂).2.1)
            (dtIdx m hm (pairB (eCross k₂).1) (eCross k₂).2.2)
            (dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1) (hCrossA k₂) (hCrossB k₂)
          rw [hCA] at h2
          have htri := abs_add_le
            (dtDot (pairA (eCross k₁).1) (pCross k₂) - dtDot (pairA (eCross k₁).1) (pCross k₁))
            (dtDot (pairA (eCross k₁).1) (pCross k₁) - dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1))
          have hsum_eq : (dtDot (pairA (eCross k₁).1) (pCross k₂) - dtDot (pairA (eCross k₁).1) (pCross k₁)) +
              (dtDot (pairA (eCross k₁).1) (pCross k₁) - dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1)) =
              dtDot (pairA (eCross k₁).1) (pCross k₂) - dtOffset (pairA (eCross k₁).1) (dtIdx m hm (pairA (eCross k₁).1) (eCross k₁).2.1) := by ring
          rw [hsum_eq] at htri
          rw [abs_sub_comm (dtDot (pairA (eCross k₁).1) (pCross k₂)) (dtDot (pairA (eCross k₁).1) (pCross k₁))] at htri
          exact distSq_gt_of_dtDot_sep (c := pairA (eCross k₁).1) (by linarith)
        · have h1 := hCrossB k₁
          have h2 := dt_cross_third_sep (eCross k₂).1
            (dtIdx m hm (pairA (eCross k₂).1) (eCross k₂).2.1)
            (dtIdx m hm (pairB (eCross k₂).1) (eCross k₂).2.2)
            (dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2) (hCrossA k₂) (hCrossB k₂)
          rw [hCB] at h2
          have htri := abs_add_le
            (dtDot (pairB (eCross k₁).1) (pCross k₂) - dtDot (pairB (eCross k₁).1) (pCross k₁))
            (dtDot (pairB (eCross k₁).1) (pCross k₁) - dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2))
          have hsum_eq : (dtDot (pairB (eCross k₁).1) (pCross k₂) - dtDot (pairB (eCross k₁).1) (pCross k₁)) +
              (dtDot (pairB (eCross k₁).1) (pCross k₁) - dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2)) =
              dtDot (pairB (eCross k₁).1) (pCross k₂) - dtOffset (pairB (eCross k₁).1) (dtIdx m hm (pairB (eCross k₁).1) (eCross k₁).2.2) := by ring
          rw [hsum_eq] at htri
          rw [abs_sub_comm (dtDot (pairB (eCross k₁).1) (pCross k₂)) (dtDot (pairB (eCross k₁).1) (pCross k₁))] at htri
          exact distSq_gt_of_dtDot_sep (c := pairB (eCross k₁).1) (by linarith)
    have hCross_Tri : ∀ (k₁ : Fin (3 * m ^ 2)) (x : Pt2) (j0 j1 j2 : ℤ) (s : ℝ),
        |s| = 9 / 10 →
        dtDot 0 x = dtOffset 0 j0 + s →
        dtDot 1 x = dtOffset 1 j1 + s →
        dtDot 2 x = dtOffset 2 j2 + s →
        (4 / 625 : ℝ) < distSq (pCross k₁) x := by
      intro k₁ x j0 j1 j2 s hs hx0 hx1 hx2
      have h1 := hCrossA k₁
      set c0 := pairA (eCross k₁).1
      set ja := dtIdx m hm c0 (eCross k₁).2.1
      have hxc_all : ∀ c : Fin 3, ∃ jc : ℤ, dtDot c x = dtOffset c jc + s := by
        intro c
        fin_cases c
        · exact ⟨j0, hx0⟩
        · exact ⟨j1, hx1⟩
        · exact ⟨j2, hx2⟩
      have htri_off : (9 / 10 : ℝ) ≤ |dtDot c0 x - dtOffset c0 ja| := by
        obtain ⟨jc, hjc⟩ := hxc_all c0
        rw [hjc]
        have hdiff : dtOffset c0 jc + s - dtOffset c0 ja = (27 / 5 : ℝ) * ((jc - ja : ℤ) : ℝ) + s := by
          unfold dtOffset; push_cast; ring
        rw [hdiff]
        by_cases h0 : jc = ja
        · subst h0; simp [hs]
        · have h1z := one_le_abs_int_cast (sub_ne_zero.mpr h0)
          have hrev := abs_sub_abs_le_abs_sub ((27 / 5 : ℝ) * ((jc - ja : ℤ) : ℝ)) (-s)
          rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 5), hs] at hrev
          linarith
      have htri := abs_add_le
        (dtDot c0 x - dtDot c0 (pCross k₁))
        (dtDot c0 (pCross k₁) - dtOffset c0 ja)
      have hsum_eq : (dtDot c0 x - dtDot c0 (pCross k₁)) + (dtDot c0 (pCross k₁) - dtOffset c0 ja) =
          dtDot c0 x - dtOffset c0 ja := by ring
      rw [hsum_eq] at htri
      rw [abs_sub_comm (dtDot c0 x) (dtDot c0 (pCross k₁))] at htri
      exact distSq_gt_of_dtDot_sep (c := c0) (by linarith)
    have hUp_Up : ∀ k₁ k₂ : Fin (upTri m).card, k₁ ≠ k₂ → (4 / 625 : ℝ) < distSq (pUp k₁) (pUp k₂) := by
      intro k₁ k₂ hne
      have hpe : (eUp k₁).1 ≠ (eUp k₂).1 := fun h => hne (eUp.injective (Subtype.ext h))
      rcases ne_or_eq (eUp k₁).1.1 (eUp k₂).1.1 with h0 | h0
      · have hsep : (1 / 5 : ℝ) ≤ |dtDot 0 (pUp k₁) - dtDot 0 (pUp k₂)| := by
          dsimp only [pUp]
          have ha1 := dtDot_crossPt_A 0 (eUp k₁).1.1 (eUp k₁).1.2 (-(9 / 10)) (-(9 / 10))
          have ha2 := dtDot_crossPt_A 0 (eUp k₂).1.1 (eUp k₂).1.2 (-(9 / 10)) (-(9 / 10))
          simp only [pairA] at ha1 ha2
          rw [ha1, ha2]; simp only [dtOffset, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
          have hsub : (27 / 5 : ℝ) * ((eUp k₁).1.1 : ℝ) + -(9 / 10) - ((27 / 5 : ℝ) * ((eUp k₂).1.1 : ℝ) + -(9 / 10)) =
              (27 / 5 : ℝ) * (((eUp k₁).1.1 - (eUp k₂).1.1 : ℤ) : ℝ) := by push_cast; ring
          rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 5)]
          have h1z := one_le_abs_int_cast (sub_ne_zero.mpr h0)
          linarith
        exact distSq_gt_of_dtDot_sep hsep
      · have h1 : (eUp k₁).1.2 ≠ (eUp k₂).1.2 := fun h => hpe (Prod.ext h0 h)
        have hsep : (1 / 5 : ℝ) ≤ |dtDot 1 (pUp k₁) - dtDot 1 (pUp k₂)| := by
          dsimp only [pUp]
          have hb1 := dtDot_crossPt_B 0 (eUp k₁).1.1 (eUp k₁).1.2 (-(9 / 10)) (-(9 / 10))
          have hb2 := dtDot_crossPt_B 0 (eUp k₂).1.1 (eUp k₂).1.2 (-(9 / 10)) (-(9 / 10))
          simp only [pairB] at hb1 hb2
          rw [hb1, hb2]; simp only [dtOffset, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
          have hsub : (27 / 5 : ℝ) * ((eUp k₁).1.2 : ℝ) + -(9 / 10) - ((27 / 5 : ℝ) * ((eUp k₂).1.2 : ℝ) + -(9 / 10)) =
              (27 / 5 : ℝ) * (((eUp k₁).1.2 - (eUp k₂).1.2 : ℤ) : ℝ) := by push_cast; ring
          rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 5)]
          have h1z := one_le_abs_int_cast (sub_ne_zero.mpr h1)
          linarith
        exact distSq_gt_of_dtDot_sep hsep
    have hDn_Dn : ∀ k₁ k₂ : Fin (dnTri m).card, k₁ ≠ k₂ → (4 / 625 : ℝ) < distSq (pDn k₁) (pDn k₂) := by
      intro k₁ k₂ hne
      have hpe : (eDn k₁).1 ≠ (eDn k₂).1 := fun h => hne (eDn.injective (Subtype.ext h))
      rcases ne_or_eq (eDn k₁).1.1 (eDn k₂).1.1 with h0 | h0
      · have hsep : (1 / 5 : ℝ) ≤ |dtDot 0 (pDn k₁) - dtDot 0 (pDn k₂)| := by
          dsimp only [pDn]
          have ha1 := dtDot_crossPt_A 0 (eDn k₁).1.1 (eDn k₁).1.2 (9 / 10) (9 / 10)
          have ha2 := dtDot_crossPt_A 0 (eDn k₂).1.1 (eDn k₂).1.2 (9 / 10) (9 / 10)
          simp only [pairA] at ha1 ha2
          rw [ha1, ha2]; simp only [dtOffset, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
          have hsub : (27 / 5 : ℝ) * ((eDn k₁).1.1 : ℝ) + (9 / 10) - ((27 / 5 : ℝ) * ((eDn k₂).1.1 : ℝ) + (9 / 10)) =
              (27 / 5 : ℝ) * (((eDn k₁).1.1 - (eDn k₂).1.1 : ℤ) : ℝ) := by push_cast; ring
          rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 5)]
          have h1z := one_le_abs_int_cast (sub_ne_zero.mpr h0)
          linarith
        exact distSq_gt_of_dtDot_sep hsep
      · have h1 : (eDn k₁).1.2 ≠ (eDn k₂).1.2 := fun h => hpe (Prod.ext h0 h)
        have hsep : (1 / 5 : ℝ) ≤ |dtDot 1 (pDn k₁) - dtDot 1 (pDn k₂)| := by
          dsimp only [pDn]
          have hb1 := dtDot_crossPt_B 0 (eDn k₁).1.1 (eDn k₁).1.2 (9 / 10) (9 / 10)
          have hb2 := dtDot_crossPt_B 0 (eDn k₂).1.1 (eDn k₂).1.2 (9 / 10) (9 / 10)
          simp only [pairB] at hb1 hb2
          rw [hb1, hb2]; simp only [dtOffset, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
          have hsub : (27 / 5 : ℝ) * ((eDn k₁).1.2 : ℝ) + (9 / 10) - ((27 / 5 : ℝ) * ((eDn k₂).1.2 : ℝ) + (9 / 10)) =
              (27 / 5 : ℝ) * (((eDn k₁).1.2 - (eDn k₂).1.2 : ℤ) : ℝ) := by push_cast; ring
          rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 5)]
          have h1z := one_le_abs_int_cast (sub_ne_zero.mpr h1)
          linarith
        exact distSq_gt_of_dtDot_sep hsep
    have hUp_Dn : ∀ (k₁ : Fin (upTri m).card) (k₂ : Fin (dnTri m).card),
        (4 / 625 : ℝ) < distSq (pUp k₁) (pDn k₂) := by
      intro k₁ k₂
      have hsep : (1 / 5 : ℝ) ≤ |dtDot 0 (pUp k₁) - dtDot 0 (pDn k₂)| := by
        dsimp only [pUp, pDn]
        have ha1 := dtDot_crossPt_A 0 (eUp k₁).1.1 (eUp k₁).1.2 (-(9 / 10)) (-(9 / 10))
        have ha2 := dtDot_crossPt_A 0 (eDn k₂).1.1 (eDn k₂).1.2 (9 / 10) (9 / 10)
        simp only [pairA] at ha1 ha2
        rw [ha1, ha2]; simp only [dtOffset, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
        have hsub : (27 / 5 : ℝ) * ((eUp k₁).1.1 : ℝ) + -(9 / 10) - ((27 / 5 : ℝ) * ((eDn k₂).1.1 : ℝ) + 9 / 10) =
            (9 / 5 : ℝ) * ((3 * ((eUp k₁).1.1 - (eDn k₂).1.1) - 1 : ℤ) : ℝ) := by push_cast; ring
        rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 5)]
        have h1z := one_le_abs_int_cast (z := 3 * ((eUp k₁).1.1 - (eDn k₂).1.1) - 1) (by omega)
        linarith
      exact distSq_gt_of_dtDot_sep hsep
    intro j₁ j₂ hne
    have hr_sq : (r j₁ + r j₂) ^ 2 ≤ 4 / 625 := by
      have h1 := hr_pos j₁
      have h2 := hr_pos j₂
      have h3 := hr_le j₁
      have h4 := hr_le j₂
      nlinarith
    refine lt_of_le_of_lt hr_sq ?_
    revert hne
    refine Fin.addCases ?_ ?_ j₁
    · intro k₁
      refine Fin.addCases ?_ ?_ j₂
      · intro k₂ hne
        simpa [p] using hCross_Cross k₁ k₂ (fun h => hne (by subst h; rfl))
      · intro t₂ _
        refine Fin.addCases ?_ ?_ t₂
        · intro u₂
          simp only [p, Fin.addCases_left, Fin.addCases_right]
          refine hCross_Tri k₁ (pUp u₂) (eUp u₂).1.1 (eUp u₂).1.2 (-((eUp u₂).1.1 + (eUp u₂).1.2)) (-(9 / 10))
            (by norm_num) ?_ ?_ ?_
          · have := dtDot_crossPt_A 0 (eUp u₂).1.1 (eUp u₂).1.2 (-(9 / 10)) (-(9 / 10))
            simpa [pUp, pairA] using this
          · have := dtDot_crossPt_B 0 (eUp u₂).1.1 (eUp u₂).1.2 (-(9 / 10)) (-(9 / 10))
            simpa [pUp, pairB] using this
          · have := dtDot_crossPt_C 0 (eUp u₂).1.1 (eUp u₂).1.2 (-(9 / 10)) (-(9 / 10))
            simp only [pairA, pairB, pairC, dtOffset, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero] at this ⊢
            dsimp only [pUp]; push_cast; linarith
        · intro d₂
          simp only [p, Fin.addCases_left, Fin.addCases_right]
          refine hCross_Tri k₁ (pDn d₂) (eDn d₂).1.1 (eDn d₂).1.2 (-((eDn d₂).1.1 + (eDn d₂).1.2) - 1) (9 / 10)
            (by norm_num) ?_ ?_ ?_
          · have := dtDot_crossPt_A 0 (eDn d₂).1.1 (eDn d₂).1.2 (9 / 10) (9 / 10)
            simpa [pDn, pairA] using this
          · have := dtDot_crossPt_B 0 (eDn d₂).1.1 (eDn d₂).1.2 (9 / 10) (9 / 10)
            simpa [pDn, pairB] using this
          · have := dtDot_crossPt_C 0 (eDn d₂).1.1 (eDn d₂).1.2 (9 / 10) (9 / 10)
            simp only [pairA, pairB, pairC, dtOffset, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero] at this ⊢
            dsimp only [pDn]; push_cast; linarith
    · intro t₁
      refine Fin.addCases ?_ ?_ j₂
      · intro k₂ _
        rw [distSq_comm]
        refine Fin.addCases ?_ ?_ t₁
        · intro u₁
          simp only [p, Fin.addCases_left, Fin.addCases_right]
          refine hCross_Tri k₂ (pUp u₁) (eUp u₁).1.1 (eUp u₁).1.2 (-((eUp u₁).1.1 + (eUp u₁).1.2)) (-(9 / 10))
            (by norm_num) ?_ ?_ ?_
          · have := dtDot_crossPt_A 0 (eUp u₁).1.1 (eUp u₁).1.2 (-(9 / 10)) (-(9 / 10))
            simpa [pUp, pairA] using this
          · have := dtDot_crossPt_B 0 (eUp u₁).1.1 (eUp u₁).1.2 (-(9 / 10)) (-(9 / 10))
            simpa [pUp, pairB] using this
          · have := dtDot_crossPt_C 0 (eUp u₁).1.1 (eUp u₁).1.2 (-(9 / 10)) (-(9 / 10))
            simp only [pairA, pairB, pairC, dtOffset, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero] at this ⊢
            dsimp only [pUp]; push_cast; linarith
        · intro d₁
          simp only [p, Fin.addCases_left, Fin.addCases_right]
          refine hCross_Tri k₂ (pDn d₁) (eDn d₁).1.1 (eDn d₁).1.2 (-((eDn d₁).1.1 + (eDn d₁).1.2) - 1) (9 / 10)
            (by norm_num) ?_ ?_ ?_
          · have := dtDot_crossPt_A 0 (eDn d₁).1.1 (eDn d₁).1.2 (9 / 10) (9 / 10)
            simpa [pDn, pairA] using this
          · have := dtDot_crossPt_B 0 (eDn d₁).1.1 (eDn d₁).1.2 (9 / 10) (9 / 10)
            simpa [pDn, pairB] using this
          · have := dtDot_crossPt_C 0 (eDn d₁).1.1 (eDn d₁).1.2 (9 / 10) (9 / 10)
            simp only [pairA, pairB, pairC, dtOffset, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero] at this ⊢
            dsimp only [pDn]; push_cast; linarith
      · intro t₂
        refine Fin.addCases ?_ ?_ t₁
        · intro u₁
          refine Fin.addCases ?_ ?_ t₂
          · intro u₂ hne
            simpa [p] using hUp_Up u₁ u₂ (fun h => hne (by subst h; rfl))
          · intro d₂ _
            simpa [p] using hUp_Dn u₁ d₂
        · intro d₁
          refine Fin.addCases ?_ ?_ t₂
          · intro u₂ _
            rw [distSq_comm]
            simpa [p] using hUp_Dn u₂ d₁
          · intro d₂ hne
            simpa [p] using hDn_Dn d₁ d₂ (fun h => hne (by subst h; rfl))
  exact ⟨p, r, c, R_core, hR_nonneg, hr_pos, hc_pos, hR_bound, hdisj, hhess, hbdy⟩
