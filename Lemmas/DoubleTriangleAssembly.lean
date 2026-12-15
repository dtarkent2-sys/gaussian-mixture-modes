module

public import Lemmas.GmmSlabFoundation
public import Lemmas.FanCounting
public import Lemmas.DoubleTriangleCoreCert
public import Lemmas.DoubleTriangleFanCert
public import Lemmas.DoubleTriangleFan

@[expose] public section

set_option autoImplicit false

open Set Finset

namespace GmmModes

private lemma famAngle_eq_dtAngle (c : Fin 3) : famAngle c = dtAngle c := by
  fin_cases c <;> rfl

private lemma famOffset_eq_dtOffset (m : ℕ) (c : Fin 3) (j : Fin m) :
    famOffset m c j = dtOffset c (famOffsetInt m c j) := by
  unfold famOffset dtOffset fanL
  fin_cases c <;> simp <;> norm_num

private lemma famOffsetInt_mem (m : ℕ) (c : Fin 3) (j : Fin m) :
    famOffsetInt m c j ∈ dtIdxSet m c := by
  have him := famOffsetInt_image m c
  have hmem : famOffsetInt m c j ∈ (Finset.univ : Finset (Fin m)).image (famOffsetInt m c) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [him] at hmem
  fin_cases c <;> simpa [dtIdxSet] using hmem

private noncomputable def famIdxEquiv (m : ℕ) (hm : 0 < m) (c : Fin 3) :
    Fin m ≃ dtIdxSet m c :=
  Equiv.ofBijective
    (fun j => ⟨famOffsetInt m c j, famOffsetInt_mem m c j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => (famOffsetInt_strictMono m c).injective (Subtype.ext_iff.mp h),
       by simp [dtIdxSet_card m hm c]⟩)

private def idxPairEquiv (m : ℕ) (hm : 0 < m) : Fin 3 × Fin m ≃ Fin (3 * m) where
  toFun p := ⟨p.1.1 * m + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
  invFun i := (⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩, ⟨i.1 % m, Nat.mod_lt i.1 hm⟩)
  left_inv p := by
    ext
    · change (p.1.1 * m + p.2.1) / m = p.1.1
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt p.2.2, zero_add]
    · change (p.1.1 * m + p.2.1) % m = p.2.1
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  right_inv i := by
    ext
    change (i.1 / m) * m + i.1 % m = i.1
    rw [Nat.mul_comm, Nat.div_add_mod]

private noncomputable def fanZeroPairEquiv (m : ℕ) (hm : 0 < m) :
    Fin 3 × Fin m ≃ Fin 3 × Fin m where
  toFun p := (p.1, (famIdxEquiv m hm p.1).symm (dtIdxEquiv m hm p.1 p.2))
  invFun p := (p.1, (dtIdxEquiv m hm p.1).symm (famIdxEquiv m hm p.1 p.2))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private noncomputable def fanZeroEquiv (m : ℕ) (hm : 0 < m) : Fin (3 * m) ≃ Fin (3 * m) :=
  finProdFinEquiv.symm.trans ((fanZeroPairEquiv m hm).trans (idxPairEquiv m hm))

private lemma fanSlab_zero_eq_dtSlabs (m : ℕ) (hm : 0 < m) (i : Fin (3 * m)) :
    fanSlab m hm 0 (fanZeroEquiv m hm i) = dtSlabs m hm i := by
  let p := finProdFinEquiv.symm i
  let c : Fin 3 := p.1
  let k : Fin m := p.2
  let j : Fin m := (famIdxEquiv m hm c).symm (dtIdxEquiv m hm c k)
  have heqv : fanZeroEquiv m hm i = idxPairEquiv m hm (c, j) := rfl
  have h1 : (⟨(idxPairEquiv m hm (c, j)).1 / m,
      Nat.div_lt_of_lt_mul (by linarith [(idxPairEquiv m hm (c, j)).2])⟩ : Fin 3) = c := by
    refine Fin.ext ?_
    dsimp [idxPairEquiv]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
  have h2 : (⟨(idxPairEquiv m hm (c, j)).1 % m,
      Nat.mod_lt (idxPairEquiv m hm (c, j)).1 hm⟩ : Fin m) = j := by
    refine Fin.ext ?_
    dsimp [idxPairEquiv]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  have hfan : fanSlab m hm 0 (fanZeroEquiv m hm i) = fanSlabCF m 0 c j := by
    rw [heqv]
    unfold fanSlab
    rw [h1, h2]
  rw [hfan]
  have hang : famAngle c + Real.arctan (0 * fanAlpha m j) = dtAngle c := by
    rw [zero_mul, Real.arctan_zero, add_zero, famAngle_eq_dtAngle]
  have hsig : fanSigma m 0 j = 1 := by
    unfold fanSigma
    simp
  have hj_idx : famOffsetInt m c j = dtIdx m hm c k := by
    have hsub : famIdxEquiv m hm c j = dtIdxEquiv m hm c k := (famIdxEquiv m hm c).apply_symm_apply _
    exact congrArg Subtype.val hsub
  have hoff : famOffset m c j / fanSigma m 0 j = dtOffset c (dtIdx m hm c k) := by
    rw [hsig, div_one, ← hj_idx, famOffset_eq_dtOffset]
  change Slab2D.mk (famAngle c + Real.arctan (0 * fanAlpha m j)) (famOffset m c j / fanSigma m 0 j) =
      ⟨dtAngle c, dtOffset c (dtIdx m hm c k)⟩
  rw [hang, hoff]

private lemma slabDensity_fanZero (m : ℕ) (hm : 0 < m) (x : Pt2) :
    slabDensity (fanSlab m hm 0) x = slabDensity (dtSlabs m hm) x := by
  unfold slabDensity
  symm
  refine Fintype.sum_equiv (fanZeroEquiv m hm) _ _ fun i => ?_
  rw [fanSlab_zero_eq_dtSlabs m hm i]

private lemma fanSlab_angle_continuous (m : ℕ) (hm : 0 < m) (i : Fin (3 * m)) :
    Continuous (fun ε => (fanSlab m hm ε i).angle) := by
  unfold fanSlab fanSlabCF
  simp only
  fun_prop

private lemma fanSlab_offset_continuous (m : ℕ) (hm : 0 < m) (i : Fin (3 * m)) :
    Continuous (fun ε => (fanSlab m hm ε i).offset) := by
  unfold fanSlab fanSlabCF
  simp only
  refine continuous_const.div ?_ fun ε => (fanSigma_pos m ε _).ne'
  unfold fanSigma
  fun_prop

private lemma sqrt_distSq_triangle (a b : Pt2) :
    Real.sqrt (distSq a (0, 0)) ≤ Real.sqrt (distSq a b) + Real.sqrt (distSq b (0, 0)) := by
  have hcs : ((a.1 - b.1) * b.1 + (a.2 - b.2) * b.2) ^ 2 ≤ distSq a b * distSq b (0, 0) := by
    unfold distSq
    nlinarith [sq_nonneg ((a.1 - b.1) * b.2 - (a.2 - b.2) * b.1)]
  have hprod : (a.1 - b.1) * b.1 + (a.2 - b.2) * b.2 ≤ Real.sqrt (distSq a b) * Real.sqrt (distSq b (0, 0)) := by
    calc (a.1 - b.1) * b.1 + (a.2 - b.2) * b.2
        ≤ |(a.1 - b.1) * b.1 + (a.2 - b.2) * b.2| := le_abs_self _
      _ = Real.sqrt (((a.1 - b.1) * b.1 + (a.2 - b.2) * b.2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (distSq a b * distSq b (0, 0)) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (distSq a b) * Real.sqrt (distSq b (0, 0)) :=
          Real.sqrt_mul (by unfold distSq; positivity) _
  have hsq : distSq a (0, 0) ≤ (Real.sqrt (distSq a b) + Real.sqrt (distSq b (0, 0))) ^ 2 := by
    have ha : distSq a (0, 0) = distSq a b + distSq b (0, 0) + 2 * ((a.1 - b.1) * b.1 + (a.2 - b.2) * b.2) := by
      unfold distSq; ring
    rw [ha, add_sq, Real.sq_sqrt (by unfold distSq; positivity), Real.sq_sqrt (by unfold distSq; positivity)]
    linarith
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩

theorem gmm_modes_2d_two_thirds_proved :
    ∀ m : ℕ, 0 < m →
      ∃ M : EqualWeightGMM2D (3 * m),
        HasAtLeastModes (gmmDensity M) (Nat.choose (3 * m + 1) 2 + (3 * m ^ 2) / 2) := by
  intro m hm
  obtain ⟨p_c, r_c, c_c, R_core, hR_nn, hr_c, hc_c, hR_c, hdisj_c, hhess_c, hbdy_c⟩ :=
    double_triangle_core_certificates m hm
  have hhess0 : ∀ j : Fin (dtCoreCount m), ∀ x ∈ closedDisk (p_c j) (r_c j), ∀ h : Pt2,
      (∑ i : Fin (3 * m), ((normProj (fanSlab m hm 0 i) x) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlab m hm 0 i) x) ^ 2) *
        (Real.cos (fanSlab m hm 0 i).angle * h.1 + Real.sin (fanSlab m hm 0 i).angle * h.2) ^ 2) ≤
      -(c_c j) * (h.1 ^ 2 + h.2 ^ 2) := by
    intro j x hx h
    have heqv :
        (∑ i : Fin (3 * m), ((normProj (dtSlabs m hm i) x) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (dtSlabs m hm i) x) ^ 2) *
          (Real.cos (dtSlabs m hm i).angle * h.1 + Real.sin (dtSlabs m hm i).angle * h.2) ^ 2) =
        (∑ i : Fin (3 * m), ((normProj (fanSlab m hm 0 i) x) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlab m hm 0 i) x) ^ 2) *
          (Real.cos (fanSlab m hm 0 i).angle * h.1 + Real.sin (fanSlab m hm 0 i).angle * h.2) ^ 2) := by
      refine Fintype.sum_equiv (fanZeroEquiv m hm) _ _ fun i => ?_
      rw [fanSlab_zero_eq_dtSlabs m hm i]
    rw [← heqv]
    exact hhess_c j x hx h
  have hbdy0 : ∀ j : Fin (dtCoreCount m), ∀ y : Pt2, distSq y (p_c j) = (r_c j) ^ 2 →
      slabDensity (fanSlab m hm 0) y < slabDensity (fanSlab m hm 0) (p_c j) := by
    intro j y hy
    rw [slabDensity_fanZero, slabDensity_fanZero]
    exact hbdy_c j y hy
  obtain ⟨δ_core, hδc_pos, hcore_pers⟩ :=
    double_triangle_fan_persistence (fanSlab m hm)
      (fanSlab_angle_continuous m hm) (fanSlab_offset_continuous m hm)
      p_c r_c c_c hr_c hc_c hhess0 hbdy0
  let R_rad : ℝ := ∑ j : Fin (dtCoreCount m), r_c j
  let R_total : ℝ := R_core + R_rad
  obtain ⟨δ_fan, hδf_pos, hfan_pers⟩ := fanSlab_same_family_mode_disks m hm R_total
  obtain ⟨δ_np, hδnp_pos, hnp_spec⟩ := fanSlab_nonparallel m hm
  let ε : ℝ := min (min δ_core δ_fan) δ_np / 2
  have hε_pos : 0 < ε := by positivity
  have hε_core : |ε| < δ_core := by
    rw [abs_of_pos hε_pos]
    have hle : min (min δ_core δ_fan) δ_np ≤ δ_core := le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp only [ε]; linarith
  have hε_fan : ε < δ_fan := by
    have hle : min (min δ_core δ_fan) δ_np ≤ δ_fan := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp only [ε]; linarith
  have hε_np : ε < δ_np := by
    have hle : min (min δ_core δ_fan) δ_np ≤ δ_np := min_le_right _ _
    dsimp only [ε]; linarith
  obtain ⟨hconc_c, hbdy_c'⟩ := hcore_pers ε hε_core
  obtain ⟨p_f, r_f, c_f, hr_f, hc_f, hconc_f, hbdy_f, hdisj_f, hfar_f⟩ :=
    hfan_pers ε hε_pos hε_fan
  have hnonpar := hnp_spec ε hε_pos hε_np
  let N : ℕ := dtCoreCount m + 3 * Nat.choose m 2
  let p_all : Fin N → Pt2 := Fin.addCases p_c p_f
  let r_all : Fin N → ℝ := Fin.addCases r_c r_f
  let c_all : Fin N → ℝ := Fin.addCases (fun j => c_c j / 2) c_f
  have hr_all : ∀ j : Fin N, 0 < r_all j := by
    refine Fin.addCases ?_ ?_
    · intro j; simpa [r_all] using hr_c j
    · intro j; simpa [r_all] using hr_f j
  have hconc_all : ∀ j : Fin N, IsStronglyConcaveOn (slabDensity (fanSlab m hm ε)) (closedDisk (p_all j) (r_all j)) (c_all j) := by
    refine Fin.addCases ?_ ?_
    · intro j; simpa [p_all, r_all, c_all] using hconc_c j
    · intro j; simpa [p_all, r_all, c_all] using hconc_f j
  have hbdy_all : ∀ j : Fin N, ∀ y : Pt2, distSq y (p_all j) = (r_all j) ^ 2 →
      slabDensity (fanSlab m hm ε) y < slabDensity (fanSlab m hm ε) (p_all j) := by
    refine Fin.addCases ?_ ?_
    · intro j y hy
      simp only [p_all, r_all, Fin.addCases_left] at hy ⊢
      exact hbdy_c' j y hy
    · intro j y hy
      simp only [p_all, r_all, Fin.addCases_right] at hy ⊢
      exact hbdy_f j y hy
  have hcross_cf : ∀ (j₁ : Fin (dtCoreCount m)) (j₂ : Fin (3 * Nat.choose m 2)),
      (r_c j₁ + r_f j₂) ^ 2 < distSq (p_c j₁) (p_f j₂) := by
    intro j₁ j₂
    have hr1 : r_c j₁ ≤ R_rad := Finset.single_le_sum (fun j _ => (hr_c j).le) (Finset.mem_univ j₁)
    have hp1_norm : Real.sqrt (distSq (p_c j₁) (0, 0)) ≤ R_core :=
      (Real.sqrt_le_iff).mpr ⟨hR_nn, hR_c j₁⟩
    have htri := sqrt_distSq_triangle (p_f j₂) (p_c j₁)
    have hfar := hfar_f j₂
    have hsep : r_c j₁ + r_f j₂ < Real.sqrt (distSq (p_c j₁) (p_f j₂)) := by
      rw [distSq_comm]
      dsimp only [R_total] at hfar
      linarith
    have hpos : 0 < r_c j₁ + r_f j₂ := add_pos (hr_c j₁) (hr_f j₂)
    have hsq := pow_lt_pow_left₀ hsep hpos.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by unfold distSq; positivity)] at hsq
  have hdisj_all : ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → (r_all j₁ + r_all j₂) ^ 2 < distSq (p_all j₁) (p_all j₂) := by
    intro j₁ j₂ hne
    revert hne
    refine Fin.addCases ?_ ?_ j₁
    · intro a₁
      refine Fin.addCases ?_ ?_ j₂
      · intro a₂ hne
        simpa [p_all, r_all] using hdisj_c a₁ a₂ (fun h => hne (by subst h; rfl))
      · intro b₂ _
        simpa [p_all, r_all] using hcross_cf a₁ b₂
    · intro b₁
      refine Fin.addCases ?_ ?_ j₂
      · intro a₂ _
        simp only [p_all, r_all, Fin.addCases_left, Fin.addCases_right]
        rw [add_comm, distSq_comm]
        exact hcross_cf a₂ b₁
      · intro b₂ hne
        simpa [p_all, r_all] using hdisj_f b₁ b₂ (fun h => hne (by subst h; rfl))
  obtain ⟨M, hM⟩ := slab_lifting_theorem_proved (3 * m) N (by omega)
    (fanSlab m hm ε) hnonpar p_all r_all hr_all c_all hdisj_all hconc_all hbdy_all
  have hcount : N + 3 * m = Nat.choose (3 * m + 1) 2 + (3 * m ^ 2) / 2 := by
    have h1 : N + 3 * m = fanCount m + 3 * m := by
      dsimp only [N]
      unfold dtCoreCount fanCount
      omega
    rw [h1, fan_count_lifted m]
  exact ⟨M, hcount ▸ hM⟩

end GmmModes
