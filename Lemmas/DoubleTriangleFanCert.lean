module

public import Lemmas.GmmSlabFoundation
public import Lemmas.FanCounting
public import Lemmas.DoubleTriangleCore
public import Lemmas.SlabConcavity

@[expose] public section

set_option autoImplicit false

namespace GmmModes

/-- Spacing between consecutive slabs in each family. -/
noncomputable def fanL : ℝ := 27 / 5

/-- Half-width of the local active-coordinate box. -/
noncomputable def fanBoxB : ℝ := 9 / 50

/-- Geometric base for the fan slopes `α_j = B^j`. -/
def fanBase (m : ℕ) : ℝ := 20 * (m : ℝ)

/-- The three 120-degree family angles. -/
noncomputable def famAngle : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => Real.pi - Real.pi / 3
  | ⟨2, _⟩ => -(Real.pi - Real.pi / 3)

/-- Starting integer index of `fam01Idx m`. -/
def fam01Start (m : ℕ) : ℤ :=
  if m % 2 = 0 then -(m / 2 : ℤ) else -((m - 1 : ℤ) / 2)

/-- Starting integer index of `fam2Idx m`. -/
def fam2Start (m : ℕ) : ℤ :=
  if m % 2 = 0 then -(m / 2 : ℤ) + 1 else -((m - 1 : ℤ) / 2)

/-- Integer offset index for family `c` and ordinal `j : Fin m`. -/
def famOffsetInt (m : ℕ) (c : Fin 3) (j : Fin m) : ℤ :=
  (if c.1 = 2 then fam2Start m else fam01Start m) + (j.1 : ℤ)

lemma famOffsetInt_strictMono (m : ℕ) (c : Fin 3) : StrictMono (famOffsetInt m c) := by
  intro j k hjk
  have hz : (j.1 : ℤ) < (k.1 : ℤ) := by exact_mod_cast (show j.1 < k.1 from hjk)
  unfold famOffsetInt
  omega

lemma famOffsetInt_image (m : ℕ) (c : Fin 3) :
    (Finset.univ : Finset (Fin m)).image (famOffsetInt m c) =
      (if c.1 = 2 then fam2Idx m else fam01Idx m) := by
  let s := if c.1 = 2 then fam2Start m else fam01Start m
  have hi : (if c.1 = 2 then fam2Idx m else fam01Idx m) = Finset.Ico s (s + (m : ℤ)) := by
    dsimp only [s]
    by_cases hc : c.1 = 2
    · simp only [hc, ite_true, fam2Idx, fam2Start]
      split_ifs <;> congr 1 <;> omega
    · simp only [hc, ite_false, fam01Idx, fam01Start]
      split_ifs <;> congr 1 <;> omega
  rw [hi]
  ext j
  simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    change s ≤ s + (k.1 : ℤ) ∧ s + (k.1 : ℤ) < s + (m : ℤ)
    have hk := k.isLt
    omega
  · rintro ⟨hj₁, hj₂⟩
    let k := (j - s).toNat
    have hk : (k : ℤ) = j - s := Int.toNat_of_nonneg (by omega)
    have hkm : k < m := by omega
    exact ⟨⟨k, hkm⟩, by change s + (k : ℤ) = j; omega⟩

/-- Unnormalized offset with step `fanL = 27/5` and the double-triangle half-phase in family 2. -/
noncomputable def famOffset (m : ℕ) (c : Fin 3) (j : Fin m) : ℝ :=
  fanL * (famOffsetInt m c j : ℝ) + if c.1 = 2 then fanL / 2 else 0

/-- Slope multiplier `α_j = B^j`. -/
def fanAlpha (m : ℕ) (j : Fin m) : ℝ :=
  (fanBase m) ^ (j.1 : ℕ)

/-- Normalization factor `σ(ε, j) = √(1 + (ε α_j)^2)`. -/
noncomputable def fanSigma (m : ℕ) (ε : ℝ) (j : Fin m) : ℝ :=
  Real.sqrt (1 + (ε * fanAlpha m j) ^ 2)

/-- Slab for family `c : Fin 3` and ordinal `j : Fin m`. -/
noncomputable def fanSlabCF (m : ℕ) (ε : ℝ) (c : Fin 3) (j : Fin m) : Slab2D where
  angle := famAngle c + Real.arctan (ε * fanAlpha m j)
  offset := famOffset m c j / fanSigma m ε j

/-- Flattened `3 * m` slab family indexed by `Fin (3 * m)`. -/
noncomputable def fanSlab (m : ℕ) (hm : 0 < m) (ε : ℝ) (i : Fin (3 * m)) : Slab2D :=
  fanSlabCF m ε ⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩ ⟨i.1 % m, Nat.mod_lt i.1 hm⟩

lemma famOffset_sub (m : ℕ) (c : Fin 3) (j k : Fin m) :
    famOffset m c j - famOffset m c k = fanL * ((j.1 : ℝ) - (k.1 : ℝ)) := by
  unfold famOffset famOffsetInt
  push_cast
  ring

lemma fanBase_ge_twenty (m : ℕ) (hm : 0 < m) : (20 : ℝ) ≤ fanBase m := by
  unfold fanBase
  have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

lemma fanBase_pos (m : ℕ) (hm : 0 < m) : 0 < fanBase m := by
  linarith [fanBase_ge_twenty m hm]

lemma fanAlpha_pos (m : ℕ) (hm : 0 < m) (j : Fin m) : 0 < fanAlpha m j := by
  unfold fanAlpha
  exact pow_pos (fanBase_pos m hm) j.1

lemma fanAlpha_strictMono (m : ℕ) (hm : 0 < m) {q r : Fin m} (hqr : q.1 < r.1) :
    fanAlpha m q < fanAlpha m r := by
  unfold fanAlpha
  exact pow_lt_pow_right₀ (by linarith [fanBase_ge_twenty m hm]) hqr

lemma fanSigma_ge_one (m : ℕ) (ε : ℝ) (j : Fin m) : 1 ≤ fanSigma m ε j := by
  unfold fanSigma
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (ε * fanAlpha m j)])

lemma fanSigma_pos (m : ℕ) (ε : ℝ) (j : Fin m) : 0 < fanSigma m ε j := by
  linarith [fanSigma_ge_one m ε j]

lemma fanSigma_le_of_mul_le (m : ℕ) {ε : ℝ} (j : Fin m) (h : |ε * fanAlpha m j| ≤ 1 / 10) :
    fanSigma m ε j ≤ 101 / 100 := by
  unfold fanSigma
  rw [Real.sqrt_le_left (by norm_num)]
  have hsq : (ε * fanAlpha m j) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

/-- Normal projection in family `c`: `w_c(x) = cos θ_c * x₁ + sin θ_c * x₂`. -/
noncomputable def famN (c : Fin 3) (x : Pt2) : ℝ :=
  Real.cos (famAngle c) * x.1 + Real.sin (famAngle c) * x.2

/-- Tangential projection in family `c`: `t_c(x) = -sin θ_c * x₁ + cos θ_c * x₂`. -/
noncomputable def famT (c : Fin 3) (x : Pt2) : ℝ :=
  -Real.sin (famAngle c) * x.1 + Real.cos (famAngle c) * x.2

lemma normProj_fanSlabCF (m : ℕ) (ε : ℝ) (c : Fin 3) (j : Fin m) (x : Pt2) :
    normProj (fanSlabCF m ε c j) x =
      (famN c x + ε * fanAlpha m j * famT c x - famOffset m c j) / fanSigma m ε j := by
  unfold normProj fanSlabCF famN famT fanSigma
  simp only
  rw [Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan]
  have hpos : 0 < Real.sqrt (1 + (ε * fanAlpha m j) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hne : Real.sqrt (1 + (ε * fanAlpha m j) ^ 2) ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

lemma dirProj_fanSlabCF (m : ℕ) (ε : ℝ) (c : Fin 3) (j : Fin m) (x y : Pt2) :
    dirProj (fanSlabCF m ε c j) x y =
      (famN c (y.1 - x.1, y.2 - x.2) +
        ε * fanAlpha m j * famT c (y.1 - x.1, y.2 - x.2)) / fanSigma m ε j := by
  unfold dirProj fanSlabCF famN famT fanSigma
  simp only
  rw [Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan]
  have hpos : 0 < Real.sqrt (1 + (ε * fanAlpha m j) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hne : Real.sqrt (1 + (ε * fanAlpha m j) ^ 2) ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

private lemma sin_famAngle_diff_add_ne_zero (c₁ c₂ : Fin 3) (hc : c₁ ≠ c₂)
    {δa : ℝ} (hδa_lo : -(1 / 2 : ℝ) < δa) (hδa_hi : δa < 1 / 2) :
    Real.sin ((famAngle c₁ - famAngle c₂) + δa) ≠ 0 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  fin_cases c₁ <;> fin_cases c₂
  · exact absurd rfl hc
  · have hneg : Real.sin ((famAngle ⟨0, by decide⟩ - famAngle ⟨1, by decide⟩) + δa) =
        -Real.sin (-(famAngle ⟨0, by decide⟩ - famAngle ⟨1, by decide⟩ + δa)) := by
      rw [Real.sin_neg, neg_neg]
    have hpos := Real.sin_pos_of_pos_of_lt_pi
      (by unfold famAngle; linarith : 0 < -(famAngle ⟨0, by decide⟩ - famAngle ⟨1, by decide⟩ + δa))
      (by unfold famAngle; linarith)
    linarith
  · have hpos := Real.sin_pos_of_pos_of_lt_pi
      (by unfold famAngle; linarith : 0 < famAngle ⟨0, by decide⟩ - famAngle ⟨2, by decide⟩ + δa)
      (by unfold famAngle; linarith)
    linarith
  · have hpos := Real.sin_pos_of_pos_of_lt_pi
      (by unfold famAngle; linarith : 0 < famAngle ⟨1, by decide⟩ - famAngle ⟨0, by decide⟩ + δa)
      (by unfold famAngle; linarith)
    linarith
  · exact absurd rfl hc
  · have hshift : Real.sin (famAngle ⟨1, by decide⟩ - famAngle ⟨2, by decide⟩ + δa) =
        -Real.sin ((famAngle ⟨1, by decide⟩ - famAngle ⟨2, by decide⟩ + δa) - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    have hpos := Real.sin_pos_of_pos_of_lt_pi
      (by unfold famAngle; linarith : 0 < (famAngle ⟨1, by decide⟩ - famAngle ⟨2, by decide⟩ + δa) - Real.pi)
      (by unfold famAngle; linarith)
    linarith
  · have hneg : Real.sin ((famAngle ⟨2, by decide⟩ - famAngle ⟨0, by decide⟩) + δa) =
        -Real.sin (-(famAngle ⟨2, by decide⟩ - famAngle ⟨0, by decide⟩ + δa)) := by
      rw [Real.sin_neg, neg_neg]
    have hpos := Real.sin_pos_of_pos_of_lt_pi
      (by unfold famAngle; linarith : 0 < -(famAngle ⟨2, by decide⟩ - famAngle ⟨0, by decide⟩ + δa))
      (by unfold famAngle; linarith)
    linarith
  · have hshift : Real.sin (famAngle ⟨2, by decide⟩ - famAngle ⟨1, by decide⟩ + δa) =
        Real.sin ((famAngle ⟨2, by decide⟩ - famAngle ⟨1, by decide⟩ + δa) + 2 * Real.pi) := by
      rw [Real.sin_add_two_pi]
    have hpos := Real.sin_pos_of_pos_of_lt_pi
      (by unfold famAngle; linarith : 0 < (famAngle ⟨2, by decide⟩ - famAngle ⟨1, by decide⟩ + δa) + 2 * Real.pi)
      (by unfold famAngle; linarith)
    linarith
  · exact absurd rfl hc

/-- Nonparallelism of the normalized-offset arctan fan for all sufficiently small `ε > 0`. -/
theorem fanSlab_nonparallel (m : ℕ) (hm : 0 < m) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ ε : ℝ, 0 < ε → ε < δ₁ →
      ∀ i₁ i₂ : Fin (3 * m), i₁ ≠ i₂ →
        Real.sin ((fanSlab m hm ε i₁).angle - (fanSlab m hm ε i₂).angle) ≠ 0 := by
  refine ⟨1 / (4 * (fanBase m) ^ m), by positivity [fanBase_pos m hm], ?_⟩
  intro ε hε0 hε1 i₁ i₂ hne
  let c₁ : Fin 3 := ⟨i₁.1 / m, Nat.div_lt_of_lt_mul (by linarith [i₁.2])⟩
  let j₁ : Fin m := ⟨i₁.1 % m, Nat.mod_lt i₁.1 hm⟩
  let c₂ : Fin 3 := ⟨i₂.1 / m, Nat.div_lt_of_lt_mul (by linarith [i₂.2])⟩
  let j₂ : Fin m := ⟨i₂.1 % m, Nat.mod_lt i₂.1 hm⟩
  change Real.sin ((fanSlabCF m ε c₁ j₁).angle - (fanSlabCF m ε c₂ j₂).angle) ≠ 0
  unfold fanSlabCF
  simp only
  by_cases hc : c₁ = c₂
  · rw [hc]
    have hj : j₁ ≠ j₂ := by
      intro hjeq
      apply hne
      apply Fin.ext
      have h1 := Nat.div_add_mod i₁.1 m
      have h2 := Nat.div_add_mod i₂.1 m
      have hc1 : i₁.1 / m = i₂.1 / m := by simpa [c₁, c₂] using congrArg Fin.val hc
      have hj1 : i₁.1 % m = i₂.1 % m := by simpa [j₁, j₂] using congrArg Fin.val hjeq
      nlinarith
    have hdiff : famAngle c₂ + Real.arctan (ε * fanAlpha m j₁) -
        (famAngle c₂ + Real.arctan (ε * fanAlpha m j₂)) =
        Real.arctan (ε * fanAlpha m j₁) - Real.arctan (ε * fanAlpha m j₂) := by ring
    rw [hdiff]
    have hlt1 : Real.arctan (ε * fanAlpha m j₁) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hgt1 : -(Real.pi / 2) < Real.arctan (ε * fanAlpha m j₁) := Real.neg_pi_div_two_lt_arctan _
    have hlt2 : Real.arctan (ε * fanAlpha m j₂) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hgt2 : -(Real.pi / 2) < Real.arctan (ε * fanAlpha m j₂) := Real.neg_pi_div_two_lt_arctan _
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
    · have ha : ε * fanAlpha m j₁ < ε * fanAlpha m j₂ :=
        mul_lt_mul_of_pos_left (fanAlpha_strictMono m hm hlt) hε0
      have hat : Real.arctan (ε * fanAlpha m j₁) < Real.arctan (ε * fanAlpha m j₂) :=
        Real.arctan_strictMono ha
      have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < Real.arctan (ε * fanAlpha m j₂) - Real.arctan (ε * fanAlpha m j₁)) (by linarith)
      have hneg : Real.sin (Real.arctan (ε * fanAlpha m j₁) - Real.arctan (ε * fanAlpha m j₂)) =
          -Real.sin (Real.arctan (ε * fanAlpha m j₂) - Real.arctan (ε * fanAlpha m j₁)) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    · have ha : ε * fanAlpha m j₂ < ε * fanAlpha m j₁ :=
        mul_lt_mul_of_pos_left (fanAlpha_strictMono m hm hgt) hε0
      have hat : Real.arctan (ε * fanAlpha m j₂) < Real.arctan (ε * fanAlpha m j₁) :=
        Real.arctan_strictMono ha
      have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < Real.arctan (ε * fanAlpha m j₁) - Real.arctan (ε * fanAlpha m j₂)) (by linarith)
      linarith
  · have hat_bound : ∀ j : Fin m, |Real.arctan (ε * fanAlpha m j)| < 1 / 4 := by
      intro j
      have hα_le : fanAlpha m j ≤ (fanBase m) ^ m := by
        unfold fanAlpha
        exact pow_le_pow_right₀ (by linarith [fanBase_ge_twenty m hm]) j.2.le
      have hmul : ε * fanAlpha m j < 1 / 4 := by
        have hpos : 0 < (fanBase m) ^ m := pow_pos (fanBase_pos m hm) m
        have h1 : ε * (fanBase m) ^ m < 1 / 4 := by
          have := mul_lt_mul_of_pos_right hε1 hpos
          field_simp [hpos.ne'] at this
          linarith
        nlinarith [hα_le, hε0]
      have hnn : 0 ≤ ε * fanAlpha m j := mul_nonneg hε0.le (fanAlpha_pos m hm j).le
      have h0 : 0 ≤ Real.arctan (ε * fanAlpha m j) := by
        rw [← Real.arctan_zero]
        exact Real.arctan_mono hnn
      rw [abs_of_nonneg h0]
      have hle : Real.arctan (ε * fanAlpha m j) ≤ ε * fanAlpha m j := by
        have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (ε * fanAlpha m j),
            deriv (fun t => t - Real.arctan t) x ≥ 0 := by
          intro x _
          have hd : HasDerivAt (fun t => t - Real.arctan t) (1 - 1 / (1 + x ^ 2)) x :=
            (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
          rw [hd.deriv]
          have h1 : 1 / (1 + x ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]
            nlinarith [sq_nonneg x]
          linarith
        have hmono : MonotoneOn (fun t => t - Real.arctan t) (Set.Icc 0 (ε * fanAlpha m j)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) ?_ ?_
          · intro x _
            exact ((hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)).differentiableAt.differentiableWithinAt
          · intro x hx
            exact hderiv x (interior_subset hx)
        have hval := hmono ⟨le_rfl, hnn⟩ ⟨hnn, le_rfl⟩ hnn
        simp only [sub_zero, Real.arctan_zero] at hval
        linarith
      linarith
    have h1 := hat_bound j₁
    have h2 := hat_bound j₂
    let δa := Real.arctan (ε * fanAlpha m j₁) - Real.arctan (ε * fanAlpha m j₂)
    have hδa : |δa| < 1 / 2 := by
      have := abs_sub (Real.arctan (ε * fanAlpha m j₁)) (Real.arctan (ε * fanAlpha m j₂))
      linarith
    have hrewrite : famAngle c₁ + Real.arctan (ε * fanAlpha m j₁) -
        (famAngle c₂ + Real.arctan (ε * fanAlpha m j₂)) =
        (famAngle c₁ - famAngle c₂) + δa := by ring
    rw [hrewrite]
    exact sin_famAngle_diff_add_ne_zero c₁ c₂ hc (abs_lt.mp hδa).1 (abs_lt.mp hδa).2

/-! ### Stage 2: Exponential Decay and Inactive Same-Family Bounds -/

private lemma exp_neg_half_sq_le {x : ℝ} (hx : 0 < |x|) :
    Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ 46080 / |x| ^ 12 := by
  have hnn : 0 ≤ x ^ 2 / 2 := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hnn 7
  have hterm : (x ^ 2 / 2) ^ 6 / (Nat.factorial 6 : ℝ) ≤
      ∑ i ∈ Finset.range 7, (x ^ 2 / 2) ^ i / (Nat.factorial i : ℝ) := by
    exact Finset.single_le_sum (f := fun i => (x ^ 2 / 2) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (by simp)
  have h6 : (x ^ 2 / 2) ^ 6 / (Nat.factorial 6 : ℝ) = |x| ^ 12 / 46080 := by
    have hpow : |x| ^ 12 = (x ^ 2) ^ 6 := by
      rw [← sq_abs x]; ring
    rw [hpow]
    norm_num [Nat.factorial]
    ring
  have hge : |x| ^ 12 / 46080 ≤ Real.exp (x ^ 2 / 2) := by linarith
  have harg : -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2 / 2) := by ring
  rw [harg, Real.exp_neg]
  rw [le_div_iff₀ (pow_pos hx 12)]
  have hexp_pos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hexp_pos.le)
  rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
  nlinarith

private lemma abs_mul_exp_neg_half_sq_le {x : ℝ} (hx : 0 < |x|) :
    |x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ 46080 / |x| ^ 11 := by
  have h := mul_le_mul_of_nonneg_left (exp_neg_half_sq_le hx) (abs_nonneg x)
  have heq : |x| * (46080 / |x| ^ 12) = 46080 / |x| ^ 11 := by
    field_simp [hx.ne']
  linarith

private lemma sq_mul_exp_neg_half_sq_le {x : ℝ} (hx : 0 < |x|) :
    x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ 46080 / |x| ^ 10 := by
  have h := mul_le_mul_of_nonneg_left (exp_neg_half_sq_le hx) (sq_nonneg x)
  have heq : x ^ 2 * (46080 / |x| ^ 12) = 46080 / |x| ^ 10 := by
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [hsq]
    field_simp [hx.ne']
  linarith

private lemma sum_inv_pow_eight_range (N : ℕ) :
    ∑ n ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (n : ℝ) ^ 8 ≤ 2 := by
  have htele : ∀ k : ℕ, ∑ n ∈ Finset.Ico 2 (k + 2),
      ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [hsub]
      push_cast
      ring
  cases N with
  | zero => simp
  | succ k =>
    have hsplit : Finset.Ico 1 (k + 2) = insert 1 (Finset.Ico 2 (k + 2)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 8 = 1 := by norm_num
    rw [h1]
    have hle : ∑ n ∈ Finset.Ico 2 (k + 2), (1 : ℝ) / (n : ℝ) ^ 8 ≤
        (1 / 4 : ℝ) * ∑ n ∈ Finset.Ico 2 (k + 2),
          ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hsub]
      have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hdiff : (1 / 4 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / (4 * (n : ℝ) * ((n : ℝ) - 1)) := by
        field_simp [hn0.ne', hn1.ne'] <;> ring
      rw [hdiff]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have hpow : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ (by norm_num) hnr 2
      have hprod := mul_le_mul_of_nonneg_left h4 (sq_nonneg (n : ℝ))
      refine le_trans ?_ hpow
      nlinarith only [hprod, hn0]
    rw [htele k] at hle
    have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma sum_inv_pow_eight_finset (S : Finset ℕ) (h0 : 0 ∉ S) :
    ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ 8 ≤ 2 := by
  by_cases hne : S.Nonempty
  · let N := S.max' hne
    have hsub : S ⊆ Finset.Ico 1 (N + 1) := by
      intro n hn
      rw [Finset.mem_Ico]
      refine ⟨?_, Nat.lt_succ_of_le (Finset.le_max' S n hn)⟩
      have : n ≠ 0 := fun h => h0 (h ▸ hn)
      omega
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (sum_inv_pow_eight_range N)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Normalized slope ratio `β_k = (α_k - α_q) / (α_r - α_q)`. -/
noncomputable def fanBeta (m : ℕ) (q r k : Fin m) : ℝ :=
  (fanAlpha m k - fanAlpha m q) / (fanAlpha m r - fanAlpha m q)

/-- Separation scale `b_k`: `|k - q|` for `k < r`, and `β_k` for `k > r`. -/
noncomputable def fanScale (m : ℕ) (q r k : Fin m) : ℝ :=
  if k.1 < r.1 then |(k.1 : ℝ) - (q.1 : ℝ)| else fanBeta m q r k

private lemma fanBeta_lt_bound (m : ℕ) (hm : 0 < m) {q r k : Fin m}
    (hqr : q.1 < r.1) (hkr : k.1 < r.1) :
    |fanBeta m q r k| ≤ 1 / (fanBase m - 1) := by
  have hB : (20 : ℝ) ≤ fanBase m := fanBase_ge_twenty m hm
  have hBpos : 0 < fanBase m := by linarith
  have hΔ : 0 < fanAlpha m r - fanAlpha m q := sub_pos.mpr (fanAlpha_strictMono m hm hqr)
  have hαr_eq : fanAlpha m r = fanBase m * (fanBase m) ^ (r.1 - 1) := by
    unfold fanAlpha
    conv_lhs => rw [show r.1 = (r.1 - 1) + 1 by omega, pow_succ, mul_comm]
  have hαq_le : fanAlpha m q ≤ (fanBase m) ^ (r.1 - 1) := by
    unfold fanAlpha
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hαk_le : fanAlpha m k ≤ (fanBase m) ^ (r.1 - 1) := by
    unfold fanAlpha
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hnum : |fanAlpha m k - fanAlpha m q| ≤ (fanBase m) ^ (r.1 - 1) := by
    rw [abs_le]
    have hq0 := (fanAlpha_pos m hm q).le
    have hk0 := (fanAlpha_pos m hm k).le
    constructor <;> linarith
  have hden : (fanBase m - 1) * (fanBase m) ^ (r.1 - 1) ≤ fanAlpha m r - fanAlpha m q := by
    nlinarith [hαr_eq, hαq_le]
  unfold fanBeta
  rw [abs_div, abs_of_pos hΔ, div_le_div_iff₀ hΔ (by linarith)]
  nlinarith

private lemma fanBeta_gt_bound (m : ℕ) (hm : 0 < m) {q r k : Fin m}
    (hqr : q.1 < r.1) (hkr : r.1 < k.1) :
    fanBase m ≤ fanBeta m q r k := by
  have hB : (20 : ℝ) ≤ fanBase m := fanBase_ge_twenty m hm
  have hBpos : 0 < fanBase m := by linarith
  have hΔ : 0 < fanAlpha m r - fanAlpha m q := sub_pos.mpr (fanAlpha_strictMono m hm hqr)
  have hαk_ge : fanBase m * fanAlpha m r ≤ fanAlpha m k := by
    unfold fanAlpha
    have : (fanBase m) ^ (r.1 + 1) ≤ (fanBase m) ^ k.1 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    rw [pow_succ, mul_comm] at this
    exact this
  unfold fanBeta
  rw [le_div_iff₀ hΔ]
  have hq0 := (fanAlpha_pos m hm q).le
  nlinarith

private lemma fanScale_ge_one (m : ℕ) (hm : 0 < m) {q r k : Fin m}
    (hqr : q.1 < r.1) (hkq : k ≠ q) (hkr : k ≠ r) :
    1 ≤ fanScale m q r k := by
  unfold fanScale
  split_ifs with hlt
  · have hne : k.1 ≠ q.1 := fun h => hkq (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have : (1 : ℝ) ≤ (q.1 : ℝ) - (k.1 : ℝ) := by
        have : k.1 + 1 ≤ q.1 := h1
        exact_mod_cast (by omega : 1 ≤ (q.1 : ℤ) - (k.1 : ℤ))
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (1 : ℝ) ≤ (k.1 : ℝ) - (q.1 : ℝ) := by
        have : q.1 + 1 ≤ k.1 := h2
        exact_mod_cast (by omega : 1 ≤ (k.1 : ℤ) - (q.1 : ℤ))
      rw [abs_of_pos (by linarith)]
      linarith
  · have hgt : r.1 < k.1 := by
      have hne : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
      omega
    linarith [fanBeta_gt_bound m hm hqr hgt, fanBase_ge_twenty m hm]

private lemma fanBeta_abs_le_scale (m : ℕ) (hm : 0 < m) {q r k : Fin m}
    (hqr : q.1 < r.1) (hkq : k ≠ q) (hkr : k ≠ r) :
    |fanBeta m q r k| ≤ fanScale m q r k := by
  have h1 := fanScale_ge_one m hm hqr hkq hkr
  unfold fanScale at h1 ⊢
  split_ifs with hlt
  · simp only [hlt, ↓reduceIte] at h1
    have hb := fanBeta_lt_bound m hm hqr hlt
    have hB := fanBase_ge_twenty m hm
    have hle1 : 1 / (fanBase m - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  · have hgt : r.1 < k.1 := by
      have hne : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
      omega
    have hb := fanBeta_gt_bound m hm hqr hgt
    have hB := fanBase_ge_twenty m hm
    rw [abs_of_nonneg (by linarith)]

private lemma fanOneSubBeta_abs_le_two_scale (m : ℕ) (hm : 0 < m) {q r k : Fin m}
    (hqr : q.1 < r.1) (hkq : k ≠ q) (hkr : k ≠ r) :
    |1 - fanBeta m q r k| ≤ 2 * fanScale m q r k := by
  have h1 := fanScale_ge_one m hm hqr hkq hkr
  have h2 := fanBeta_abs_le_scale m hm hqr hkq hkr
  have htri : |1 - fanBeta m q r k| ≤ |1| + |fanBeta m q r k| := abs_sub 1 (fanBeta m q r k)
  simp only [abs_one] at htri
  linarith

private lemma inactive_same_family_lower_bound (m : ℕ) (hm : 0 < m) {q r k : Fin m}
    (hqr : q.1 < r.1) (hkq : k ≠ q) (hkr : k ≠ r)
    {u v : ℝ} (hu : |u| ≤ fanBoxB) (hv : |v| ≤ fanBoxB) :
    (477 / 100 : ℝ) * fanScale m q r k ≤
      |(1 - fanBeta m q r k) * u + fanBeta m q r k * v +
        fanL * (((q.1 : ℝ) - (k.1 : ℝ)) + ((r.1 : ℝ) - (q.1 : ℝ)) * fanBeta m q r k)| := by
  have hB : (20 : ℝ) ≤ fanBase m := fanBase_ge_twenty m hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold fanScale
  split_ifs with hlt
  · have hb := fanBeta_lt_bound m hm hqr hlt
    have h19 : 1 / (fanBase m - 1) ≤ 1 / 19 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hβ19 : |fanBeta m q r k| ≤ 1 / 19 := le_trans hb h19
    have hrq_le : ((r.1 : ℝ) - (q.1 : ℝ)) ≤ (m : ℝ) := by
      have : r.1 < m := r.2
      have : (r.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast this.le
      have : (0 : ℝ) ≤ (q.1 : ℝ) := by positivity
      linarith
    have hrq_pos : 0 ≤ (r.1 : ℝ) - (q.1 : ℝ) := by
      have : (q.1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hqr.le
      linarith
    have hrqβ : |((r.1 : ℝ) - (q.1 : ℝ)) * fanBeta m q r k| ≤ 1 / 19 := by
      rw [abs_mul, abs_of_nonneg hrq_pos]
      have hB1 : (19 : ℝ) * (m : ℝ) ≤ fanBase m - 1 := by unfold fanBase; linarith
      calc ((r.1 : ℝ) - (q.1 : ℝ)) * |fanBeta m q r k|
          ≤ (m : ℝ) * (1 / (fanBase m - 1)) := mul_le_mul hrq_le hb (abs_nonneg _) (by linarith)
        _ = (m : ℝ) / (fanBase m - 1) := by ring
        _ ≤ 1 / 19 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have huv : |(1 - fanBeta m q r k) * u + fanBeta m q r k * v| ≤ (21 / 19 : ℝ) * fanBoxB := by
      have h1 : |(1 - fanBeta m q r k) * u + fanBeta m q r k * v| ≤
          |1 - fanBeta m q r k| * |u| + |fanBeta m q r k| * |v| := by
        calc |(1 - fanBeta m q r k) * u + fanBeta m q r k * v|
            ≤ |(1 - fanBeta m q r k) * u| + |fanBeta m q r k * v| := abs_add_le _ _
          _ = |1 - fanBeta m q r k| * |u| + |fanBeta m q r k| * |v| := by rw [abs_mul, abs_mul]
      have h2 : |1 - fanBeta m q r k| ≤ 1 + |fanBeta m q r k| := by
        simpa using abs_sub (1 : ℝ) (fanBeta m q r k)
      have h3 : (1 + |fanBeta m q r k|) * fanBoxB + |fanBeta m q r k| * fanBoxB ≤
          (21 / 19 : ℝ) * fanBoxB := by
        unfold fanBoxB; nlinarith
      have h4 : |1 - fanBeta m q r k| * |u| ≤ (1 + |fanBeta m q r k|) * fanBoxB :=
        mul_le_mul h2 hu (abs_nonneg _) (by positivity)
      have h5 : |fanBeta m q r k| * |v| ≤ |fanBeta m q r k| * fanBoxB :=
        mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      linarith
    have hkq_ge : (1 : ℝ) ≤ |(k.1 : ℝ) - (q.1 : ℝ)| := by
      have h1 := fanScale_ge_one m hm hqr hkq hkr
      unfold fanScale at h1
      simpa [hlt] using h1
    have hmain_eq : (1 - fanBeta m q r k) * u + fanBeta m q r k * v +
        fanL * (((q.1 : ℝ) - (k.1 : ℝ)) + ((r.1 : ℝ) - (q.1 : ℝ)) * fanBeta m q r k) =
        fanL * ((q.1 : ℝ) - (k.1 : ℝ)) +
        (((1 - fanBeta m q r k) * u + fanBeta m q r k * v) +
          fanL * (((r.1 : ℝ) - (q.1 : ℝ)) * fanBeta m q r k)) := by ring
    rw [hmain_eq]
    have hrev := abs_sub_abs_le_abs_add (fanL * ((q.1 : ℝ) - (k.1 : ℝ)))
      (((1 - fanBeta m q r k) * u + fanBeta m q r k * v) +
        fanL * (((r.1 : ℝ) - (q.1 : ℝ)) * fanBeta m q r k))
    have htri2 := abs_add_le ((1 - fanBeta m q r k) * u + fanBeta m q r k * v)
      (fanL * (((r.1 : ℝ) - (q.1 : ℝ)) * fanBeta m q r k))
    have hLpos : 0 < fanL := by unfold fanL; norm_num
    have hfirst : |fanL * ((q.1 : ℝ) - (k.1 : ℝ))| = fanL * |(k.1 : ℝ) - (q.1 : ℝ)| := by
      rw [abs_mul, abs_of_pos hLpos, abs_sub_comm]
    have hsecond : |fanL * (((r.1 : ℝ) - (q.1 : ℝ)) * fanBeta m q r k)| ≤ fanL * (1 / 19) := by
      rw [abs_mul, abs_of_pos hLpos]
      exact mul_le_mul_of_nonneg_left hrqβ hLpos.le
    unfold fanL fanBoxB at *
    nlinarith
  · have hgt : r.1 < k.1 := by
      have hne : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
      omega
    have hβB : fanBase m ≤ fanBeta m q r k := fanBeta_gt_bound m hm hqr hgt
    have hβpos : 0 < fanBeta m q r k := by linarith
    have hrq1 : (1 : ℝ) ≤ (r.1 : ℝ) - (q.1 : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ (r.1 : ℤ) - (q.1 : ℤ))
    have hqk_le : (k.1 : ℝ) - (q.1 : ℝ) ≤ (m : ℝ) := by
      have : (k.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast k.2.le
      have : (0 : ℝ) ≤ (q.1 : ℝ) := by positivity
      linarith
    have hqk_β : (k.1 : ℝ) - (q.1 : ℝ) ≤ fanBeta m q r k / 20 := by
      have : fanBase m = 20 * (m : ℝ) := rfl
      linarith
    have huv : |(1 - fanBeta m q r k) * u + fanBeta m q r k * v| ≤ 2 * fanBoxB * fanBeta m q r k := by
      have h1 : |(1 - fanBeta m q r k) * u + fanBeta m q r k * v| ≤
          |1 - fanBeta m q r k| * |u| + |fanBeta m q r k| * |v| := by
        calc |(1 - fanBeta m q r k) * u + fanBeta m q r k * v|
            ≤ |(1 - fanBeta m q r k) * u| + |fanBeta m q r k * v| := abs_add_le _ _
          _ = |1 - fanBeta m q r k| * |u| + |fanBeta m q r k| * |v| := by rw [abs_mul, abs_mul]
      have h2 : |1 - fanBeta m q r k| = fanBeta m q r k - 1 := by
        rw [abs_of_neg (by linarith)]; ring
      have h3 : |fanBeta m q r k| = fanBeta m q r k := abs_of_pos hβpos
      rw [h2, h3] at h1
      have h4 : (fanBeta m q r k - 1) * |u| ≤ (fanBeta m q r k - 1) * fanBoxB :=
        mul_le_mul_of_nonneg_left hu (by linarith)
      have h5 : fanBeta m q r k * |v| ≤ fanBeta m q r k * fanBoxB :=
        mul_le_mul_of_nonneg_left hv hβpos.le
      unfold fanBoxB at *
      linarith
    have hval_ge : (477 / 100 : ℝ) * fanBeta m q r k ≤
        (1 - fanBeta m q r k) * u + fanBeta m q r k * v +
        fanL * (((q.1 : ℝ) - (k.1 : ℝ)) + ((r.1 : ℝ) - (q.1 : ℝ)) * fanBeta m q r k) := by
      have huv_lo : -(2 * fanBoxB * fanBeta m q r k) ≤
          (1 - fanBeta m q r k) * u + fanBeta m q r k * v := (abs_le.mp huv).1
      have hterm1 : fanL * (-(fanBeta m q r k / 20)) ≤ fanL * ((q.1 : ℝ) - (k.1 : ℝ)) := by
        have : -(fanBeta m q r k / 20) ≤ (q.1 : ℝ) - (k.1 : ℝ) := by linarith
        unfold fanL; linarith
      have hterm2 : fanL * fanBeta m q r k ≤ fanL * (((r.1 : ℝ) - (q.1 : ℝ)) * fanBeta m q r k) := by
        have : fanBeta m q r k ≤ ((r.1 : ℝ) - (q.1 : ℝ)) * fanBeta m q r k := by nlinarith
        unfold fanL; linarith
      unfold fanL fanBoxB at *
      linarith
    exact le_trans hval_ge (le_abs_self _)

private lemma sum_inactive_scale_inv_pow_eight (m : ℕ) (hm : 0 < m) {q r : Fin m}
    (hqr : q.1 < r.1) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
      (1 : ℝ) / (fanScale m q r k) ^ 8 ≤ 5 := by
  let S := Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r)
  let S_lt := S.filter (fun k : Fin m => k.1 < q.1)
  let S_mid := S.filter (fun k : Fin m => q.1 < k.1 ∧ k.1 < r.1)
  let S_gt := S.filter (fun k : Fin m => r.1 < k.1)
  have hpart : ∑ k ∈ S, (1 : ℝ) / (fanScale m q r k) ^ 8 =
      (∑ k ∈ S_lt, (1 : ℝ) / (fanScale m q r k) ^ 8) +
      (∑ k ∈ S_mid, (1 : ℝ) / (fanScale m q r k) ^ 8) +
      (∑ k ∈ S_gt, (1 : ℝ) / (fanScale m q r k) ^ 8) := by
    have hunion : S = S_lt ∪ (S_mid ∪ S_gt) := by
      ext k
      simp only [Finset.mem_union, S_lt, S_mid, S_gt, Finset.mem_filter]
      constructor
      · intro hk
        have ⟨hkq, hkr⟩ := (Finset.mem_filter.mp hk).2
        have hne1 : k.1 ≠ q.1 := fun h => hkq (Fin.ext h)
        have hne2 : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
        simp only [hk, true_and]
        omega
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hd1 : Disjoint S_lt (S_mid ∪ S_gt) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_union, S_lt, S_mid, S_gt, Finset.mem_filter] at hk1 hk2
      omega
    have hd2 : Disjoint S_mid S_gt := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [S_mid, S_gt, Finset.mem_filter] at hk1 hk2
      omega
    rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
  have hlt_bound : ∑ k ∈ S_lt, (1 : ℝ) / (fanScale m q r k) ^ 8 ≤ 2 := by
    have hinj : Set.InjOn (fun k : Fin m => q.1 - k.1) (S_lt : Set (Fin m)) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      apply Fin.ext; omega
    have heq : ∑ k ∈ S_lt, (1 : ℝ) / (fanScale m q r k) ^ 8 =
        ∑ k ∈ S_lt, (1 : ℝ) / ((q.1 - k.1 : ℕ) : ℝ) ^ 8 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k.1 < q.1 := (Finset.mem_filter.mp hk).2
      have hkltR : (k.1 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hklt
      have hkr : k.1 < r.1 := lt_trans hklt hqr
      unfold fanScale
      simp only [hkr, ↓reduceIte]
      have hsub : ((q.1 - k.1 : ℕ) : ℝ) = (q.1 : ℝ) - (k.1 : ℝ) := by
        rw [Nat.cast_sub hklt.le]
      rw [hsub, abs_of_neg (by linarith)]
      ring_nf
    rw [heq, ← Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 8) hinj]
    refine sum_inv_pow_eight_finset _ ?_
    intro h0
    obtain ⟨k, hk, hk0⟩ := Finset.mem_image.mp h0
    have hklt : k.1 < q.1 := (Finset.mem_filter.mp hk).2
    omega
  have hmid_bound : ∑ k ∈ S_mid, (1 : ℝ) / (fanScale m q r k) ^ 8 ≤ 2 := by
    have hinj : Set.InjOn (fun k : Fin m => k.1 - q.1) (S_mid : Set (Fin m)) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      apply Fin.ext; omega
    have heq : ∑ k ∈ S_mid, (1 : ℝ) / (fanScale m q r k) ^ 8 =
        ∑ k ∈ S_mid, (1 : ℝ) / ((k.1 - q.1 : ℕ) : ℝ) ^ 8 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have ⟨hkq, hkr⟩ := (Finset.mem_filter.mp hk).2
      have hkqR : (q.1 : ℝ) < (k.1 : ℝ) := by exact_mod_cast hkq
      unfold fanScale
      simp only [hkr, ↓reduceIte]
      have hsub : ((k.1 - q.1 : ℕ) : ℝ) = (k.1 : ℝ) - (q.1 : ℝ) := by
        rw [Nat.cast_sub hkq.le]
      rw [hsub, abs_of_pos (by linarith)]
    rw [heq, ← Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 8) hinj]
    refine sum_inv_pow_eight_finset _ ?_
    intro h0
    obtain ⟨k, hk, hk0⟩ := Finset.mem_image.mp h0
    have ⟨hkq, _⟩ := (Finset.mem_filter.mp hk).2
    omega
  have hgt_bound : ∑ k ∈ S_gt, (1 : ℝ) / (fanScale m q r k) ^ 8 ≤ 1 := by
    have hterm : ∀ k ∈ S_gt, (1 : ℝ) / (fanScale m q r k) ^ 8 ≤ 1 / (m : ℝ) := by
      intro k hk
      have hkr : r.1 < k.1 := (Finset.mem_filter.mp hk).2
      have hβ : fanBase m ≤ fanBeta m q r k := fanBeta_gt_bound m hm hqr hkr
      have hsc : fanScale m q r k = fanBeta m q r k := by
        unfold fanScale; simp [not_lt.mpr hkr.le]
      rw [hsc]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hB : (m : ℝ) ≤ fanBeta m q r k := by unfold fanBase at hβ; linarith
      have hpow : (m : ℝ) ≤ (fanBeta m q r k) ^ 8 := by
        calc (m : ℝ) ≤ fanBeta m q r k := hB
          _ = (fanBeta m q r k) ^ 1 := (pow_one _).symm
          _ ≤ (fanBeta m q r k) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
      exact div_le_div_of_nonneg_left (by norm_num) hmpos hpow
    calc ∑ k ∈ S_gt, (1 : ℝ) / (fanScale m q r k) ^ 8
        ≤ ∑ _k ∈ S_gt, (1 : ℝ) / (m : ℝ) := Finset.sum_le_sum hterm
      _ = (S_gt.card : ℝ) * (1 / (m : ℝ)) := by simp
      _ ≤ (m : ℝ) * (1 / (m : ℝ)) := by
        have hcard : S_gt.card ≤ m := by
          calc S_gt.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
            _ = m := by simp
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 1 := by
        have hmpos : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp [hmpos]
  linarith

/-! ### Stage 3: Coordinate Map, Local Box Estimates, and Mode Disks -/

private lemma sum_fanSlab_eq (m : ℕ) (hm : 0 < m) (ε : ℝ) (f : Slab2D → ℝ) :
    ∑ i : Fin (3 * m), f (fanSlab m hm ε i) =
      ∑ c : Fin 3, ∑ j : Fin m, f (fanSlabCF m ε c j) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finProdFinEquiv (m := 3) (n := m)).symm _ _ ?_
  intro i
  unfold fanSlab
  simp only [finProdFinEquiv_symm_apply]
  rfl

/-- Active-coordinate slope gap `Δ = α_r - α_q`. -/
def fanDelta (m : ℕ) (q r : Fin m) : ℝ :=
  fanAlpha m r - fanAlpha m q

private lemma fanDelta_pos (m : ℕ) (hm : 0 < m) {q r : Fin m} (hqr : q.1 < r.1) :
    0 < fanDelta m q r :=
  sub_pos.mpr (fanAlpha_strictMono m hm hqr)

/-- Local coordinate `z(u, v) = (v - u + L(r - q)) / Δ`. -/
noncomputable def fanZ (m : ℕ) (q r : Fin m) (u v : ℝ) : ℝ :=
  (v - u + fanL * ((r.1 : ℝ) - (q.1 : ℝ))) / fanDelta m q r

/-- Local coordinate `w(u, v) = u + d_{c,q} - α_q z(u, v)`. -/
noncomputable def fanW (m : ℕ) (c : Fin 3) (q r : Fin m) (u v : ℝ) : ℝ :=
  u + famOffset m c q - fanAlpha m q * fanZ m q r u v

/-- Euclidean point corresponding to active coordinates `(u, v)`. -/
noncomputable def fanPt (m : ℕ) (ε : ℝ) (c : Fin 3) (q r : Fin m) (u v : ℝ) : Pt2 :=
  (fanW m c q r u v * Real.cos (famAngle c) - (fanZ m q r u v / ε) * Real.sin (famAngle c),
   fanW m c q r u v * Real.sin (famAngle c) + (fanZ m q r u v / ε) * Real.cos (famAngle c))

/-- Partial derivative vector `∂(fanPt)/∂u`. -/
noncomputable def fanPtU (m : ℕ) (ε : ℝ) (c : Fin 3) (q r : Fin m) : Pt2 :=
  ((1 + fanAlpha m q / fanDelta m q r) * Real.cos (famAngle c) +
      (1 / (ε * fanDelta m q r)) * Real.sin (famAngle c),
   (1 + fanAlpha m q / fanDelta m q r) * Real.sin (famAngle c) -
      (1 / (ε * fanDelta m q r)) * Real.cos (famAngle c))

/-- Partial derivative vector `∂(fanPt)/∂v`. -/
noncomputable def fanPtV (m : ℕ) (ε : ℝ) (c : Fin 3) (q r : Fin m) : Pt2 :=
  (-(fanAlpha m q / fanDelta m q r) * Real.cos (famAngle c) -
      (1 / (ε * fanDelta m q r)) * Real.sin (famAngle c),
   -(fanAlpha m q / fanDelta m q r) * Real.sin (famAngle c) +
      (1 / (ε * fanDelta m q r)) * Real.cos (famAngle c))

private lemma famN_fanPt (m : ℕ) (ε : ℝ) (c : Fin 3) (q r : Fin m) (u v : ℝ) :
    famN c (fanPt m ε c q r u v) = fanW m c q r u v := by
  unfold famN fanPt
  have hsc : Real.cos (famAngle c) ^ 2 + Real.sin (famAngle c) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (famAngle c)
  linear_combination fanW m c q r u v * hsc

private lemma famT_fanPt (m : ℕ) (ε : ℝ) (c : Fin 3) (q r : Fin m) (u v : ℝ) :
    famT c (fanPt m ε c q r u v) = fanZ m q r u v / ε := by
  unfold famT fanPt
  have hsc : Real.cos (famAngle c) ^ 2 + Real.sin (famAngle c) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (famAngle c)
  linear_combination (fanZ m q r u v / ε) * hsc

private lemma distSq_fanPt_origin (m : ℕ) (ε : ℝ) (c : Fin 3) (q r : Fin m) (u v : ℝ) :
    distSq (fanPt m ε c q r u v) (0, 0) =
      (fanW m c q r u v) ^ 2 + (fanZ m q r u v / ε) ^ 2 := by
  unfold distSq fanPt
  have hsc : Real.cos (famAngle c) ^ 2 + Real.sin (famAngle c) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (famAngle c)
  linear_combination ((fanW m c q r u v) ^ 2 + (fanZ m q r u v / ε) ^ 2) * hsc

private lemma same_family_num_fanPt (m : ℕ) (hm : 0 < m) {ε : ℝ} (hε : ε ≠ 0)
    (c : Fin 3) {q r : Fin m} (hqr : q.1 < r.1) (k : Fin m) (u v : ℝ) :
    famN c (fanPt m ε c q r u v) + ε * fanAlpha m k * famT c (fanPt m ε c q r u v) -
      famOffset m c k =
      (1 - fanBeta m q r k) * u + fanBeta m q r k * v +
        fanL * (((q.1 : ℝ) - (k.1 : ℝ)) + ((r.1 : ℝ) - (q.1 : ℝ)) * fanBeta m q r k) := by
  rw [famN_fanPt, famT_fanPt]
  have hΔ : fanDelta m q r ≠ 0 := (fanDelta_pos m hm hqr).ne'
  have hoff : famOffset m c q - famOffset m c k = fanL * ((q.1 : ℝ) - (k.1 : ℝ)) :=
    famOffset_sub m c q k
  unfold fanW fanZ fanBeta fanDelta at *
  field_simp [hε, hΔ]
  linear_combination (fanAlpha m r - fanAlpha m q) * hoff

/-- The inactive same-family slabs contribute at most `1/300` on the active box. -/
lemma fan_inactive_same_family_value_bound (m : ℕ) (hm : 0 < m) {ε : ℝ} (hε : ε ≠ 0)
    (c : Fin 3) {q r : Fin m} (hqr : q.1 < r.1) (hσ : ∀ k : Fin m, fanSigma m ε k ≤ 101 / 100)
    {u v : ℝ} (hu : |u| ≤ fanBoxB) (hv : |v| ≤ fanBoxB) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
      Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) ≤ 1 / 300 := by
  let I := Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r)
  have hterm : ∀ k ∈ I,
      Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) ≤
        (1 / 1500 : ℝ) * (1 / fanScale m q r k ^ 8) := by
    intro k hk
    have ⟨hkq, hkr⟩ := (Finset.mem_filter.mp hk).2
    let b := fanScale m q r k
    let R := normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)
    have hb : 1 ≤ b := fanScale_ge_one m hm hqr hkq hkr
    have hb0 : 0 < b := by linarith only [hb]
    have hR : (47 / 10 : ℝ) * b ≤ |R| := by
      dsimp only [R]
      rw [normProj_fanSlabCF, same_family_num_fanPt m hm hε c hqr k u v,
        abs_div, abs_of_pos (fanSigma_pos m ε k)]
      have hnum := inactive_same_family_lower_bound m hm hqr hkq hkr hu hv
      exact (show (47 / 10 : ℝ) * b ≤ ((477 / 100 : ℝ) * b) / (101 / 100) by
        linarith only [hb]).trans
          (div_le_div₀ (abs_nonneg _) hnum (fanSigma_pos m ε k) (hσ k))
    have hmin : 0 < (47 / 10 : ℝ) * b := by positivity
    calc Real.exp (-(1 / 2 : ℝ) * R ^ 2) ≤ 46080 / ((47 / 10 : ℝ) * b) ^ 12 :=
          (exp_neg_half_sq_le (hmin.trans_le hR)).trans
            (div_le_div_of_nonneg_left (by norm_num) (pow_pos hmin 12)
              (pow_le_pow_left₀ hmin.le hR 12))
      _ = (46080 / (47 / 10 : ℝ) ^ 12) * (1 / b ^ 12) := by rw [mul_pow]; ring
      _ ≤ (1 / 1500 : ℝ) * (1 / b ^ 8) := by
        exact mul_le_mul (by norm_num)
          (div_le_div_of_nonneg_left (by norm_num) (pow_pos hb0 8) (pow_le_pow_right₀ hb (by omega)))
          (by positivity) (by norm_num)
  calc ∑ k ∈ I, _ ≤ ∑ k ∈ I, (1 / 1500 : ℝ) * (1 / fanScale m q r k ^ 8) := Finset.sum_le_sum hterm
    _ = (1 / 1500 : ℝ) * ∑ k ∈ I, 1 / fanScale m q r k ^ 8 := by rw [Finset.mul_sum]
    _ ≤ (1 / 1500 : ℝ) * 5 := mul_le_mul_of_nonneg_left (sum_inactive_scale_inv_pow_eight m hm hqr) (by norm_num)
    _ = 1 / 300 := by norm_num

private lemma abs_sin_famAngle_sub_ge (c' c : Fin 3) (hne : c' ≠ c) :
    (4 / 5 : ℝ) ≤ |Real.sin (famAngle c' - famAngle c)| := by
  have hsq : (4 / 5 : ℝ) ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hval : |Real.sin (famAngle c' - famAngle c)| = Real.sqrt 3 / 2 := by
    fin_cases c' <;> fin_cases c
    · exact absurd rfl hne
    · unfold famAngle
      simp only [zero_sub, Real.sin_neg, abs_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
      exact abs_of_pos (by positivity)
    · unfold famAngle
      simp only [sub_neg_eq_add, zero_add, Real.sin_pi_sub, Real.sin_pi_div_three]
      exact abs_of_pos (by positivity)
    · unfold famAngle
      simp only [sub_zero, Real.sin_pi_sub, Real.sin_pi_div_three]
      exact abs_of_pos (by positivity)
    · exact absurd rfl hne
    · unfold famAngle
      have heq : (Real.pi - Real.pi / 3) - -(Real.pi - Real.pi / 3) = Real.pi / 3 + Real.pi := by ring
      rw [heq, Real.sin_add_pi, abs_neg, Real.sin_pi_div_three]
      exact abs_of_pos (by positivity)
    · unfold famAngle
      simp only [sub_zero, Real.sin_neg, abs_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
      exact abs_of_pos (by positivity)
    · unfold famAngle
      have heq : -(Real.pi - Real.pi / 3) - (Real.pi - Real.pi / 3) = -(Real.pi / 3 + Real.pi) := by ring
      rw [heq, Real.sin_neg, abs_neg, Real.sin_add_pi, abs_neg, Real.sin_pi_div_three]
      exact abs_of_pos (by positivity)
    · exact absurd rfl hne
  rw [hval]
  nlinarith [Real.sqrt_nonneg 3]

private lemma famN_cross_fanPt (m : ℕ) (ε : ℝ) (c' c : Fin 3) (q r : Fin m) (u v : ℝ) :
    famN c' (fanPt m ε c q r u v) =
      fanW m c q r u v * Real.cos (famAngle c' - famAngle c) +
        (fanZ m q r u v / ε) * Real.sin (famAngle c' - famAngle c) := by
  unfold famN fanPt
  rw [Real.cos_sub, Real.sin_sub]
  ring

private lemma famT_cross_fanPt (m : ℕ) (ε : ℝ) (c' c : Fin 3) (q r : Fin m) (u v : ℝ) :
    famT c' (fanPt m ε c q r u v) =
      -fanW m c q r u v * Real.sin (famAngle c' - famAngle c) +
        (fanZ m q r u v / ε) * Real.cos (famAngle c' - famAngle c) := by
  unfold famT fanPt
  rw [Real.cos_sub, Real.sin_sub]
  ring

private lemma fanPt_sub (m : ℕ) {ε : ℝ} (hε : ε ≠ 0) (c : Fin 3) (q r : Fin m)
    (u₁ v₁ u₂ v₂ : ℝ) :
    let p₁ := fanPt m ε c q r u₁ v₁
    let p₂ := fanPt m ε c q r u₂ v₂
    let du := u₂ - u₁
    let dv := v₂ - v₁
    p₂.1 - p₁.1 = du * (fanPtU m ε c q r).1 + dv * (fanPtV m ε c q r).1 ∧
    p₂.2 - p₁.2 = du * (fanPtU m ε c q r).2 + dv * (fanPtV m ε c q r).2 := by
  dsimp only [fanPt, fanPtU, fanPtV, fanW, fanZ]
  constructor <;> field_simp [hε] <;> ring

private lemma hasDerivAt_normProj_fanPt_u (m : ℕ) {ε : ℝ} (hε : ε ≠ 0) (c : Fin 3) (q r : Fin m)
    (s : Slab2D) (u v : ℝ) :
    HasDerivAt (fun t => normProj s (fanPt m ε c q r t v))
      (dirProj s (0, 0) (fanPtU m ε c q r)) u := by
  have hcongr : (fun t => normProj s (fanPt m ε c q r t v)) =
      (fun t => normProj s (fanPt m ε c q r 0 v) + t * dirProj s (0, 0) (fanPtU m ε c q r)) := by
    funext t
    have hsub := fanPt_sub m hε c q r 0 v t v
    dsimp only at hsub
    unfold normProj dirProj
    have h1 : (fanPt m ε c q r t v).1 = (fanPt m ε c q r 0 v).1 + t * (fanPtU m ε c q r).1 := by
      linarith [hsub.1]
    have h2 : (fanPt m ε c q r t v).2 = (fanPt m ε c q r 0 v).2 + t * (fanPtU m ε c q r).2 := by
      linarith [hsub.2]
    rw [h1, h2]
    ring
  rw [hcongr]
  simpa using ((hasDerivAt_id u).mul_const (dirProj s (0, 0) (fanPtU m ε c q r))).const_add
    (normProj s (fanPt m ε c q r 0 v))

private lemma hasDerivAt_normProj_fanPt_v (m : ℕ) {ε : ℝ} (hε : ε ≠ 0) (c : Fin 3) (q r : Fin m)
    (s : Slab2D) (u v : ℝ) :
    HasDerivAt (fun t => normProj s (fanPt m ε c q r u t))
      (dirProj s (0, 0) (fanPtV m ε c q r)) v := by
  have hcongr : (fun t => normProj s (fanPt m ε c q r u t)) =
      (fun t => normProj s (fanPt m ε c q r u 0) + t * dirProj s (0, 0) (fanPtV m ε c q r)) := by
    funext t
    have hsub := fanPt_sub m hε c q r u 0 u t
    dsimp only at hsub
    unfold normProj dirProj
    have h1 : (fanPt m ε c q r u t).1 = (fanPt m ε c q r u 0).1 + t * (fanPtV m ε c q r).1 := by
      linarith [hsub.1]
    have h2 : (fanPt m ε c q r u t).2 = (fanPt m ε c q r u 0).2 + t * (fanPtV m ε c q r).2 := by
      linarith [hsub.2]
    rw [h1, h2]
    ring
  rw [hcongr]
  simpa using ((hasDerivAt_id v).mul_const (dirProj s (0, 0) (fanPtV m ε c q r))).const_add
    (normProj s (fanPt m ε c q r u 0))

private lemma dirProj_fanPtU_same (m : ℕ) (hm : 0 < m) {ε : ℝ} (hε : ε ≠ 0)
    (c : Fin 3) {q r : Fin m} (hqr : q.1 < r.1) (k : Fin m) :
    dirProj (fanSlabCF m ε c k) (0, 0) (fanPtU m ε c q r) =
      (1 - fanBeta m q r k) / fanSigma m ε k := by
  rw [dirProj_fanSlabCF]
  have hsc : Real.cos (famAngle c) ^ 2 + Real.sin (famAngle c) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (famAngle c)
  have hΔ : fanDelta m q r ≠ 0 := (fanDelta_pos m hm hqr).ne'
  have hN : famN c ((fanPtU m ε c q r).1 - 0, (fanPtU m ε c q r).2 - 0) =
      1 + fanAlpha m q / fanDelta m q r := by
    unfold famN fanPtU; simp only [sub_zero]
    linear_combination (1 + fanAlpha m q / fanDelta m q r) * hsc
  have hT : famT c ((fanPtU m ε c q r).1 - 0, (fanPtU m ε c q r).2 - 0) =
      -(1 / (ε * fanDelta m q r)) := by
    unfold famT fanPtU; simp only [sub_zero]
    linear_combination -(1 / (ε * fanDelta m q r)) * hsc
  rw [hN, hT]
  congr 1
  unfold fanBeta fanDelta at *
  field_simp [hε, hΔ]
  ring

private lemma dirProj_fanPtV_same (m : ℕ) (hm : 0 < m) {ε : ℝ} (hε : ε ≠ 0)
    (c : Fin 3) {q r : Fin m} (hqr : q.1 < r.1) (k : Fin m) :
    dirProj (fanSlabCF m ε c k) (0, 0) (fanPtV m ε c q r) =
      fanBeta m q r k / fanSigma m ε k := by
  rw [dirProj_fanSlabCF]
  have hsc : Real.cos (famAngle c) ^ 2 + Real.sin (famAngle c) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (famAngle c)
  have hΔ : fanDelta m q r ≠ 0 := (fanDelta_pos m hm hqr).ne'
  have hN : famN c ((fanPtV m ε c q r).1 - 0, (fanPtV m ε c q r).2 - 0) =
      -(fanAlpha m q / fanDelta m q r) := by
    unfold famN fanPtV; simp only [sub_zero]
    linear_combination -(fanAlpha m q / fanDelta m q r) * hsc
  have hT : famT c ((fanPtV m ε c q r).1 - 0, (fanPtV m ε c q r).2 - 0) =
      1 / (ε * fanDelta m q r) := by
    unfold famT fanPtV; simp only [sub_zero]
    linear_combination (1 / (ε * fanDelta m q r)) * hsc
  rw [hN, hT]
  congr 1
  unfold fanBeta fanDelta at *
  field_simp [hε, hΔ]
  ring

private lemma fanPt_of_uv (m : ℕ) (hm : 0 < m) {ε : ℝ} (hε : ε ≠ 0)
    (c : Fin 3) {q r : Fin m} (hqr : q.1 < r.1) (x : Pt2) :
    let u := famN c x + ε * fanAlpha m q * famT c x - famOffset m c q
    let v := famN c x + ε * fanAlpha m r * famT c x - famOffset m c r
    fanPt m ε c q r u v = x := by
  dsimp only
  have hΔ : fanDelta m q r ≠ 0 := (fanDelta_pos m hm hqr).ne'
  have hoff : famOffset m c r - famOffset m c q = fanL * ((r.1 : ℝ) - (q.1 : ℝ)) :=
    famOffset_sub m c r q
  have hz : fanZ m q r (famN c x + ε * fanAlpha m q * famT c x - famOffset m c q)
      (famN c x + ε * fanAlpha m r * famT c x - famOffset m c r) = ε * famT c x := by
    unfold fanZ fanDelta at *
    field_simp [hΔ]
    linear_combination -hoff
  have hw : fanW m c q r (famN c x + ε * fanAlpha m q * famT c x - famOffset m c q)
      (famN c x + ε * fanAlpha m r * famT c x - famOffset m c r) = famN c x := by
    unfold fanW
    rw [hz]
    ring
  unfold fanPt
  rw [hw, hz, mul_div_cancel_left₀ _ hε]
  have hsc : Real.cos (famAngle c) ^ 2 + Real.sin (famAngle c) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (famAngle c)
  ext
  · unfold famN famT; linear_combination x.1 * hsc
  · unfold famN famT; linear_combination x.2 * hsc

private lemma dirProj_cross_bound (m : ℕ) (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (c' : Fin 3) (q r k : Fin m) (hqr : q.1 < r.1) (dir : Pt2)
    (hdir1 : |dir.1| ≤ (1 + fanAlpha m q / fanDelta m q r) + 1 / (ε * fanDelta m q r))
    (hdir2 : |dir.2| ≤ (1 + fanAlpha m q / fanDelta m q r) + 1 / (ε * fanDelta m q r)) :
    |dirProj (fanSlabCF m ε c' k) (0, 0) dir| ≤
      (2 * (1 + fanAlpha m q / fanDelta m q r) + 2 / fanDelta m q r +
        2 * (fanBase m) ^ m * (1 + fanAlpha m q / fanDelta m q r + 1 / fanDelta m q r) + 1) / ε := by
  have hΔpos : 0 < fanDelta m q r := fanDelta_pos m hm hqr
  have hBge : (20 : ℝ) ≤ fanBase m := fanBase_ge_twenty m hm
  have hA : fanAlpha m k ≤ (fanBase m) ^ m := by
    unfold fanAlpha; exact pow_le_pow_right₀ (by linarith) k.2.le
  rw [dirProj_fanSlabCF, abs_div, abs_of_pos (fanSigma_pos m ε k)]
  refine le_trans (div_le_self (abs_nonneg _) (fanSigma_ge_one m ε k)) ?_
  let M : ℝ := (1 + fanAlpha m q / fanDelta m q r) + 1 / (ε * fanDelta m q r)
  have hN : |famN c' (dir.1 - 0, dir.2 - 0)| ≤ 2 * M := by
    unfold famN; simp only [sub_zero]
    have h1 := abs_add_le (Real.cos (famAngle c') * dir.1) (Real.sin (famAngle c') * dir.2)
    rw [abs_mul, abs_mul] at h1
    have h2 : |Real.cos (famAngle c')| * |dir.1| ≤ 1 * M :=
      mul_le_mul (Real.abs_cos_le_one _) hdir1 (abs_nonneg _) (by norm_num)
    have h3 : |Real.sin (famAngle c')| * |dir.2| ≤ 1 * M :=
      mul_le_mul (Real.abs_sin_le_one _) hdir2 (abs_nonneg _) (by norm_num)
    linarith
  have hT : |famT c' (dir.1 - 0, dir.2 - 0)| ≤ 2 * M := by
    unfold famT; simp only [sub_zero]
    have h1 := abs_add_le (-Real.sin (famAngle c') * dir.1) (Real.cos (famAngle c') * dir.2)
    rw [abs_mul, abs_mul, abs_neg] at h1
    have h2 : |Real.sin (famAngle c')| * |dir.1| ≤ 1 * M :=
      mul_le_mul (Real.abs_sin_le_one _) hdir1 (abs_nonneg _) (by norm_num)
    have h3 : |Real.cos (famAngle c')| * |dir.2| ≤ 1 * M :=
      mul_le_mul (Real.abs_cos_le_one _) hdir2 (abs_nonneg _) (by norm_num)
    linarith
  have htri := abs_add_le (famN c' (dir.1 - 0, dir.2 - 0))
    (ε * fanAlpha m k * famT c' (dir.1 - 0, dir.2 - 0))
  rw [abs_mul, abs_of_pos (mul_pos hε0 (fanAlpha_pos m hm k))] at htri
  have hsum : |famN c' (dir.1 - 0, dir.2 - 0) + ε * fanAlpha m k * famT c' (dir.1 - 0, dir.2 - 0)| ≤
      2 * M + ε * fanAlpha m k * (2 * M) := by
    have hmul := mul_le_mul_of_nonneg_left hT (mul_pos hε0 (fanAlpha_pos m hm k)).le
    linarith
  refine le_trans hsum ?_
  rw [le_div_iff₀ hε0]
  have h1 : 0 ≤ 1 + fanAlpha m q / fanDelta m q r := by positivity [fanAlpha_pos m hm q]
  have hMε : ε * M ≤ (1 + fanAlpha m q / fanDelta m q r) + 1 / fanDelta m q r := by
    have heq : ε * M = ε * (1 + fanAlpha m q / fanDelta m q r) + 1 / fanDelta m q r := by
      dsimp only [M]
      field_simp [hε0.ne'] <;> ring
    rw [heq]
    exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hε1.le h1) le_rfl
  have hMε_nn : 0 ≤ ε * M := by dsimp only [M]; positivity [fanAlpha_pos m hm q]
  have hterm1 : (2 * M) * ε ≤ 2 * (1 + fanAlpha m q / fanDelta m q r) + 2 / fanDelta m q r := by
    calc (2 * M) * ε = 2 * (ε * M) := by ring
      _ ≤ 2 * ((1 + fanAlpha m q / fanDelta m q r) + 1 / fanDelta m q r) :=
        mul_le_mul_of_nonneg_left hMε (by norm_num)
      _ = _ := by ring
  have hterm2 : (ε * fanAlpha m k * (2 * M)) * ε ≤
      2 * (fanBase m) ^ m * (1 + fanAlpha m q / fanDelta m q r + 1 / fanDelta m q r) := by
    have heq : (ε * fanAlpha m k * (2 * M)) * ε = 2 * (ε * fanAlpha m k) * (ε * M) := by ring
    rw [heq]
    have hεA : ε * fanAlpha m k ≤ (fanBase m) ^ m := by
      calc ε * fanAlpha m k ≤ 1 * (fanBase m) ^ m := mul_le_mul hε1.le hA (fanAlpha_pos m hm k).le (by norm_num)
        _ = (fanBase m) ^ m := one_mul _
    have hmul := mul_le_mul hεA hMε hMε_nn (pow_nonneg (by linarith) m)
    linarith
  linarith

/-- A single explicit smallness threshold controls any positive integral power of ε. -/
private lemma fan_small_pow_mul_le {ε A C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : 0 ≤ A) (hC : 0 < C) (hs : ε < 1 / (A * C + 1)) (n : ℕ) :
    ε ^ (n + 1) * A ≤ 1 / C := by
  have hn : ε ^ n ≤ 1 := pow_le_one₀ hε.le hε1
  have hpow : ε ^ (n + 1) ≤ ε := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn hε.le
  rw [le_div_iff₀ hC, mul_assoc]
  have hAC : 0 ≤ A * C := mul_nonneg hA hC.le
  calc ε ^ (n + 1) * (A * C) ≤ ε * (A * C) := mul_le_mul_of_nonneg_right hpow hAC
    _ ≤ ε * (A * C + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hε.le
    _ ≤ 1 := ((lt_div_iff₀ (by positivity : 0 < A * C + 1)).mp hs).le

private lemma fan_linear_sq_le (a b u v : ℝ) :
    (u * a + v * b) ^ 2 ≤ (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
  nlinarith only [sq_nonneg (u * b - v * a)]

private structure FanBoxControl (m : ℕ) (c : Fin 3) (q r : Fin m)
    (R_core ε Cd : ℝ) : Prop where
  cd_pos : 0 < Cd
  eps_lt_one : ε < 1
  sigma_le : ∀ k : Fin m, fanSigma m ε k ≤ 101 / 100
  eps_cross : ε < 1 / (2 * fanDelta m q r * (fanBoxB + 1))
  eps_grad : ε < 1 / (46080 * Cd * (fanDelta m q r) ^ 11 * 160 * (3 * (m : ℝ)) + 1)
  eps_hess : ε < 1 / (92160 * Cd ^ 2 * (fanDelta m q r) ^ 10 * 4 * (3 * (m : ℝ)) + 1)
  eps_escape : ε < 5 / (fanDelta m q r * (|R_core| + 2))
  z_lo : ∀ u v : ℝ, |u| ≤ fanBoxB → |v| ≤ fanBoxB → 5 / fanDelta m q r ≤ fanZ m q r u v
  cross_num : ∀ u v : ℝ, |u| ≤ fanBoxB → |v| ≤ fanBoxB →
    ∀ c' : Fin 3, c' ≠ c → ∀ k : Fin m,
      2 / (ε * fanDelta m q r) ≤
        |famN c' (fanPt m ε c q r u v) +
          ε * fanAlpha m k * famT c' (fanPt m ε c q r u v) - famOffset m c' k|
  cross_res : ∀ u v : ℝ, |u| ≤ fanBoxB → |v| ≤ fanBoxB →
    ∀ c' : Fin 3, c' ≠ c → ∀ k : Fin m,
      1 / (ε * fanDelta m q r) ≤ |normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)|
  cross_du : ∀ (c' : Fin 3) (k : Fin m),
    |dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtU m ε c q r)| ≤ Cd / ε
  cross_dv : ∀ (c' : Fin 3) (k : Fin m),
    |dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtV m ε c q r)| ≤ Cd / ε

set_option maxHeartbeats 800000 in
/-- Uniform estimates on the escaping chart for a fixed same-family pair. -/
private lemma exists_fan_box_control (m : ℕ) (hm : 0 < m)
    (c : Fin 3) (q r : Fin m) (hqr : q.1 < r.1) (R_core : ℝ) :
    ∃ Cd δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → FanBoxControl m c q r R_core ε Cd := by
  have hΔpos : 0 < fanDelta m q r := fanDelta_pos m hm hqr
  have hBge : (20 : ℝ) ≤ fanBase m := fanBase_ge_twenty m hm
  have hBpos : 0 < fanBase m := by linarith
  have hα_le_Bm : ∀ k : Fin m, fanAlpha m k ≤ (fanBase m) ^ m := fun k => by
    unfold fanAlpha; exact pow_le_pow_right₀ (by linarith) k.2.le
  -- Uniform bounds on Z, W, and cross-family rest terms over [-fanBoxB, fanBoxB]^2
  let Zmax : ℝ := (2 * fanBoxB + fanL * (m : ℝ)) / fanDelta m q r
  let Wmax : ℝ := fanBoxB + |famOffset m c q| + fanAlpha m q * Zmax
  let Dmax : ℝ := fanL * (m : ℝ) + fanL
  let Mrest : ℝ := Wmax + Dmax + (fanBase m) ^ m * (Wmax + Zmax) + 1
  let Cd : ℝ := 2 * (1 + fanAlpha m q / fanDelta m q r) + 2 / fanDelta m q r +
      2 * (fanBase m) ^ m * (1 + fanAlpha m q / fanDelta m q r + 1 / fanDelta m q r) + 1
  have hZmax_nn : 0 ≤ Zmax := by dsimp only [Zmax]; unfold fanBoxB fanL; positivity
  have hWmax_nn : 0 ≤ Wmax := by dsimp only [Wmax]; unfold fanBoxB; positivity [fanAlpha_pos m hm q]
  have hDmax_nn : 0 ≤ Dmax := by dsimp only [Dmax]; unfold fanL; positivity
  have hMrest_pos : 0 < Mrest := by dsimp only [Mrest]; positivity
  have hCd_pos : 0 < Cd := by dsimp only [Cd]; positivity [fanAlpha_pos m hm q]
  let δ_sig : ℝ := 1 / (10 * (fanBase m) ^ m)
  let δ_cross1 : ℝ := 1 / (fanDelta m q r * Mrest)
  let δ_cross2 : ℝ := 1 / (2 * fanDelta m q r * (fanBoxB + 1))
  let δ_grad : ℝ := 1 / (46080 * Cd * (fanDelta m q r) ^ 11 * 160 * (3 * (m : ℝ)) + 1)
  let δ_hess : ℝ := 1 / (92160 * Cd ^ 2 * (fanDelta m q r) ^ 10 * 4 * (3 * (m : ℝ)) + 1)
  let δ_esc : ℝ := 5 / (fanDelta m q r * (|R_core| + 2))
  let δ : ℝ := min (min (min 1 δ_sig) (min δ_cross1 δ_cross2)) (min (min δ_grad δ_hess) δ_esc)
  have hδpos : 0 < δ := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h1 : 0 < δ_sig := by dsimp only [δ_sig]; positivity
    have h2 : 0 < δ_cross1 := by dsimp only [δ_cross1]; positivity
    have h3 : 0 < δ_cross2 := by dsimp only [δ_cross2]; unfold fanBoxB; positivity
    have h4 : 0 < δ_grad := by dsimp only [δ_grad]; positivity
    have h5 : 0 < δ_hess := by dsimp only [δ_hess]; positivity
    have h6 : 0 < δ_esc := by dsimp only [δ_esc]; positivity
    exact lt_min (lt_min (lt_min (by norm_num) h1) (lt_min h2 h3)) (lt_min (lt_min h4 h5) h6)
  refine ⟨Cd, δ, hδpos, ?_⟩
  intro ε hε0 hεδ
  have hε1 : ε < 1 := lt_of_lt_of_le hεδ (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hε_sig : ε < δ_sig := lt_of_lt_of_le hεδ (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hε_c1 : ε < δ_cross1 := lt_of_lt_of_le hεδ (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_c2 : ε < δ_cross2 := lt_of_lt_of_le hεδ (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hε_grad : ε < δ_grad := lt_of_lt_of_le hεδ (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hε_hess : ε < δ_hess := lt_of_lt_of_le hεδ (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hε_esc : ε < δ_esc := lt_of_lt_of_le hεδ (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Sigma upper bound: σ_k ≤ 101/100 for all k
  have hσ_le : ∀ k : Fin m, fanSigma m ε k ≤ 101 / 100 := by
    intro k
    apply fanSigma_le_of_mul_le
    rw [abs_of_pos (mul_pos hε0 (fanAlpha_pos m hm k))]
    have hpos : 0 < (fanBase m) ^ m := pow_pos hBpos m
    have h1 : ε * (fanBase m) ^ m < 1 / 10 := by
      have := mul_lt_mul_of_pos_right hε_sig hpos
      dsimp only [δ_sig] at this
      field_simp [hpos.ne'] at this
      linarith
    nlinarith [hα_le_Bm k, hε0]
  -- The bounded lattice index and the family-2 half-phase give a uniform offset bound.
  have hoff_le : ∀ (c' : Fin 3) (k : Fin m), |famOffset m c' k| ≤ Dmax := by
    intro c' k
    have hLpos : 0 < fanL := by unfold fanL; norm_num
    have hint : |famOffsetInt m c' k| ≤ (m : ℤ) := by
      unfold famOffsetInt fam01Start fam2Start
      have hk : k.1 < m := k.2
      split_ifs <;> rw [abs_le] <;> constructor <;> omega
    have hcast : |(famOffsetInt m c' k : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hint
    unfold famOffset
    have hphase : |(if c'.1 = 2 then fanL / 2 else 0 : ℝ)| ≤ fanL := by
      split_ifs <;> unfold fanL <;> norm_num
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hLpos]
    exact add_le_add (mul_le_mul_of_nonneg_left hcast hLpos.le) hphase
  -- Box bounds on Z and W
  have hZ_lo : ∀ u v : ℝ, |u| ≤ fanBoxB → |v| ≤ fanBoxB → 5 / fanDelta m q r ≤ fanZ m q r u v := by
    intro u v hu hv
    unfold fanZ
    refine div_le_div_of_nonneg_right ?_ hΔpos.le
    have hrq : (1 : ℝ) ≤ (r.1 : ℝ) - (q.1 : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ (r.1 : ℤ) - (q.1 : ℤ))
    have hu' := abs_le.mp hu
    have hv' := abs_le.mp hv
    unfold fanBoxB fanL at *
    linarith
  have hZ_abs : ∀ u v : ℝ, |u| ≤ fanBoxB → |v| ≤ fanBoxB → |fanZ m q r u v| ≤ Zmax := by
    intro u v hu hv
    have hlo := hZ_lo u v hu hv
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) hlo)]
    unfold fanZ
    dsimp only [Zmax]
    refine div_le_div_of_nonneg_right ?_ hΔpos.le
    have hrq : (r.1 : ℝ) - (q.1 : ℝ) ≤ (m : ℝ) := by
      have : (r.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast r.2.le
      have : (0 : ℝ) ≤ (q.1 : ℝ) := by positivity
      linarith
    have hu' := abs_le.mp hu
    have hv' := abs_le.mp hv
    unfold fanBoxB fanL at *
    linarith
  have hW_abs : ∀ u v : ℝ, |u| ≤ fanBoxB → |v| ≤ fanBoxB → |fanW m c q r u v| ≤ Wmax := by
    intro u v hu hv
    unfold fanW
    have h1 : |u + famOffset m c q - fanAlpha m q * fanZ m q r u v| ≤
        |u + famOffset m c q| + |fanAlpha m q * fanZ m q r u v| := abs_sub _ _
    have h2 : |u + famOffset m c q| ≤ |u| + |famOffset m c q| := abs_add_le _ _
    have h3 : |fanAlpha m q * fanZ m q r u v| = fanAlpha m q * |fanZ m q r u v| := by
      rw [abs_mul, abs_of_pos (fanAlpha_pos m hm q)]
    have h4 := hZ_abs u v hu hv
    dsimp only [Wmax]
    nlinarith [fanAlpha_pos m hm q]
  -- Cross-family lower bound on |normProj| and |numerator|
  have hcross_num : ∀ u v : ℝ, |u| ≤ fanBoxB → |v| ≤ fanBoxB →
      ∀ c' : Fin 3, c' ≠ c → ∀ k : Fin m,
        2 / (ε * fanDelta m q r) ≤
          |famN c' (fanPt m ε c q r u v) +
            ε * fanAlpha m k * famT c' (fanPt m ε c q r u v) - famOffset m c' k| := by
    intro u v hu hv c' hc' k
    rw [famN_cross_fanPt, famT_cross_fanPt]
    have hmain_eq : fanW m c q r u v * Real.cos (famAngle c' - famAngle c) +
        (fanZ m q r u v / ε) * Real.sin (famAngle c' - famAngle c) +
        ε * fanAlpha m k * (-fanW m c q r u v * Real.sin (famAngle c' - famAngle c) +
          (fanZ m q r u v / ε) * Real.cos (famAngle c' - famAngle c)) -
        famOffset m c' k =
        (fanZ m q r u v / ε) * Real.sin (famAngle c' - famAngle c) +
        (fanW m c q r u v * Real.cos (famAngle c' - famAngle c) - famOffset m c' k +
          fanAlpha m k * (-ε * fanW m c q r u v * Real.sin (famAngle c' - famAngle c) +
            fanZ m q r u v * Real.cos (famAngle c' - famAngle c))) := by
      field_simp [hε0.ne']
      ring
    rw [hmain_eq]
    have hrev := abs_sub_abs_le_abs_add ((fanZ m q r u v / ε) * Real.sin (famAngle c' - famAngle c))
      (fanW m c q r u v * Real.cos (famAngle c' - famAngle c) - famOffset m c' k +
        fanAlpha m k * (-ε * fanW m c q r u v * Real.sin (famAngle c' - famAngle c) +
          fanZ m q r u v * Real.cos (famAngle c' - famAngle c)))
    have hlead : 4 / (ε * fanDelta m q r) ≤
        |(fanZ m q r u v / ε) * Real.sin (famAngle c' - famAngle c)| := by
      rw [abs_mul, abs_div, abs_of_pos hε0]
      have hzlo := hZ_lo u v hu hv
      have hzpos : 0 < fanZ m q r u v := lt_of_lt_of_le (by positivity) hzlo
      rw [abs_of_pos hzpos]
      have hsin := abs_sin_famAngle_sub_ge c' c hc'
      have h1 : 5 / (ε * fanDelta m q r) ≤ fanZ m q r u v / ε := by
        rw [show 5 / (ε * fanDelta m q r) = (5 / fanDelta m q r) / ε by ring]
        exact div_le_div_of_nonneg_right hzlo hε0.le
      calc 4 / (ε * fanDelta m q r)
          = (5 / (ε * fanDelta m q r)) * (4 / 5) := by ring
        _ ≤ (fanZ m q r u v / ε) * |Real.sin (famAngle c' - famAngle c)| :=
            mul_le_mul h1 hsin (by norm_num) (by positivity)
    have hrest : |fanW m c q r u v * Real.cos (famAngle c' - famAngle c) - famOffset m c' k +
        fanAlpha m k * (-ε * fanW m c q r u v * Real.sin (famAngle c' - famAngle c) +
          fanZ m q r u v * Real.cos (famAngle c' - famAngle c))| ≤ Mrest := by
      have hcos : |Real.cos (famAngle c' - famAngle c)| ≤ 1 := Real.abs_cos_le_one _
      have hsin : |Real.sin (famAngle c' - famAngle c)| ≤ 1 := Real.abs_sin_le_one _
      have hW := hW_abs u v hu hv
      have hZ := hZ_abs u v hu hv
      have hO := hoff_le c' k
      have hA := hα_le_Bm k
      have h1 : |fanW m c q r u v * Real.cos (famAngle c' - famAngle c)| ≤ Wmax := by
        rw [abs_mul]
        calc |fanW m c q r u v| * |Real.cos (famAngle c' - famAngle c)|
            ≤ Wmax * 1 := mul_le_mul hW hcos (abs_nonneg _) hWmax_nn
          _ = Wmax := mul_one _
      have h2 : |-ε * fanW m c q r u v * Real.sin (famAngle c' - famAngle c)| ≤ Wmax := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hε0]
        calc ε * |fanW m c q r u v| * |Real.sin (famAngle c' - famAngle c)|
            ≤ (1 * Wmax) * 1 := mul_le_mul (mul_le_mul hε1.le hW (abs_nonneg _) (by norm_num)) hsin (abs_nonneg _) (by linarith)
          _ = Wmax := by ring
      have h3 : |fanZ m q r u v * Real.cos (famAngle c' - famAngle c)| ≤ Zmax := by
        rw [abs_mul]
        calc |fanZ m q r u v| * |Real.cos (famAngle c' - famAngle c)|
            ≤ Zmax * 1 := mul_le_mul hZ hcos (abs_nonneg _) hZmax_nn
          _ = Zmax := mul_one _
      have h4 : |fanAlpha m k * (-ε * fanW m c q r u v * Real.sin (famAngle c' - famAngle c) +
          fanZ m q r u v * Real.cos (famAngle c' - famAngle c))| ≤ (fanBase m) ^ m * (Wmax + Zmax) := by
        rw [abs_mul, abs_of_pos (fanAlpha_pos m hm k)]
        have hsum := abs_add_le (-ε * fanW m c q r u v * Real.sin (famAngle c' - famAngle c))
          (fanZ m q r u v * Real.cos (famAngle c' - famAngle c))
        exact mul_le_mul hA (by linarith) (abs_nonneg _) (pow_nonneg hBpos.le m)
      have h5 := abs_add_le (fanW m c q r u v * Real.cos (famAngle c' - famAngle c) - famOffset m c' k)
        (fanAlpha m k * (-ε * fanW m c q r u v * Real.sin (famAngle c' - famAngle c) +
          fanZ m q r u v * Real.cos (famAngle c' - famAngle c)))
      have h6 := abs_sub (fanW m c q r u v * Real.cos (famAngle c' - famAngle c)) (famOffset m c' k)
      dsimp only [Mrest]
      linarith
    have hM_le : Mrest ≤ 2 / (ε * fanDelta m q r) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : ε * (fanDelta m q r * Mrest) < 1 := by
        have := mul_lt_mul_of_pos_right hε_c1 (by positivity : 0 < fanDelta m q r * Mrest)
        dsimp only [δ_cross1] at this
        field_simp [(by positivity : 0 < fanDelta m q r * Mrest).ne'] at this
        linarith
      linarith
    have hsub42 : 4 / (ε * fanDelta m q r) - 2 / (ε * fanDelta m q r) = 2 / (ε * fanDelta m q r) := by ring
    linarith
  have hcross_R : ∀ u v : ℝ, |u| ≤ fanBoxB → |v| ≤ fanBoxB →
      ∀ c' : Fin 3, c' ≠ c → ∀ k : Fin m,
        1 / (ε * fanDelta m q r) ≤ |normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)| := by
    intro u v hu hv c' hc' k
    rw [normProj_fanSlabCF, abs_div, abs_of_pos (fanSigma_pos m ε k)]
    have hnum := hcross_num u v hu hv c' hc' k
    have hσ2 : fanSigma m ε k ≤ 2 := by linarith [hσ_le k]
    calc 1 / (ε * fanDelta m q r)
        = (2 / (ε * fanDelta m q r)) / 2 := by ring
      _ ≤ |famN c' (fanPt m ε c q r u v) +
            ε * fanAlpha m k * famT c' (fanPt m ε c q r u v) - famOffset m c' k| /
          fanSigma m ε k :=
          div_le_div₀ (by positivity) hnum (fanSigma_pos m ε k) hσ2
  -- Bounds on the two columns of the active-coordinate inverse.
  let A := fanAlpha m q / fanDelta m q r
  let H := 1 / (ε * fanDelta m q r)
  have hA : 0 ≤ A := div_nonneg (fanAlpha_pos m hm q).le hΔpos.le
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hUs : 0 ≤ 1 + A := by linarith only [hA]
  have hcomb : ∀ x y a b : ℝ, |x| ≤ 1 → |y| ≤ 1 → |a*x + b*y| ≤ |a| + |b| := by
    intro x y a b hx hy
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    simpa only [mul_one] using add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg a))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg b))
  have hcos := Real.abs_cos_le_one (famAngle c)
  have hsin := Real.abs_sin_le_one (famAngle c)
  have hcross_dU : ∀ (c' : Fin 3) (k : Fin m),
      |dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtU m ε c q r)| ≤ Cd / ε := by
    intro c' k
    refine dirProj_cross_bound m hm hε0 hε1 c' q r k hqr (fanPtU m ε c q r) ?_ ?_
    · change |(1 + A) * Real.cos (famAngle c) + H * Real.sin (famAngle c)| ≤ (1 + A) + H
      simpa only [abs_of_nonneg hUs, abs_of_nonneg hH] using hcomb _ _ (1 + A) H hcos hsin
    · change |(1 + A) * Real.sin (famAngle c) - H * Real.cos (famAngle c)| ≤ (1 + A) + H
      simpa only [sub_eq_add_neg, neg_mul, abs_neg, abs_of_nonneg hUs, abs_of_nonneg hH] using
        hcomb _ _ (1 + A) (-H) hsin hcos
  have hcross_dV : ∀ (c' : Fin 3) (k : Fin m),
      |dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtV m ε c q r)| ≤ Cd / ε := by
    intro c' k
    have hle : A + H ≤ (1 + A) + H := by linarith only
    refine dirProj_cross_bound m hm hε0 hε1 c' q r k hqr (fanPtV m ε c q r) ?_ ?_
    · change |-A * Real.cos (famAngle c) - H * Real.sin (famAngle c)| ≤ (1 + A) + H
      refine le_trans ?_ hle
      simpa only [sub_eq_add_neg, neg_mul, abs_neg, abs_of_nonneg hA, abs_of_nonneg hH] using
        hcomb _ _ (-A) (-H) hcos hsin
    · change |-A * Real.sin (famAngle c) + H * Real.cos (famAngle c)| ≤ (1 + A) + H
      refine le_trans ?_ hle
      simpa only [abs_neg, abs_of_nonneg hA, abs_of_nonneg hH] using hcomb _ _ (-A) H hsin hcos
  exact ⟨hCd_pos, hε1, hσ_le, hε_c2, hε_grad, hε_hess, hε_esc, hZ_lo,
    hcross_num, hcross_R, hcross_dU, hcross_dV⟩

/-- Each slab of a different family contributes uniformly at order `ε^12` on the chart. -/
private lemma fan_cross_value_bound {m : ℕ} {c : Fin 3} {q r : Fin m} {R_core ε Cd : ℝ}
    (hε : 0 < ε) (hΔ : 0 < fanDelta m q r) (ctl : FanBoxControl m c q r R_core ε Cd)
    {u v : ℝ} (hu : |u| ≤ fanBoxB) (hv : |v| ≤ fanBoxB)
    {c' : Fin 3} (hc' : c' ≠ c) (k : Fin m) :
    Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2) ≤
      46080 * (fanDelta m q r) ^ 12 * ε ^ 12 := by
  have hR := ctl.cross_res u v hu hv c' hc' k
  have hmin : 0 < 1 / (ε * fanDelta m q r) := by positivity
  refine (exp_neg_half_sq_le (hmin.trans_le hR)).trans ?_
  refine (div_le_div_of_nonneg_left (by norm_num) (pow_pos hmin 12)
    (pow_le_pow_left₀ hmin.le hR 12)).trans_eq ?_
  rw [one_div, inv_pow, div_inv_eq_mul, mul_pow]
  ring

private noncomputable def fanChartDensity (m : ℕ) (hm : 0 < m) (ε : ℝ)
    (c : Fin 3) (q r : Fin m) (uv : ℝ × ℝ) : ℝ :=
  slabDensity (fanSlab m hm ε) (fanPt m ε c q r uv.1 uv.2)

set_option maxHeartbeats 250000 in
private lemma fan_chart_interior_max (m : ℕ) (hm : 0 < m)
    (c : Fin 3) (q r : Fin m) (hqr : q.1 < r.1) {R_core ε Cd : ℝ}
    (hε0 : 0 < ε) (ctl : FanBoxControl m c q r R_core ε Cd) :
    ∃ uv ∈ Set.Ioo (-fanBoxB) fanBoxB ×ˢ Set.Ioo (-fanBoxB) fanBoxB,
      IsMaxOn (fanChartDensity m hm ε c q r)
        (Set.Icc (-fanBoxB) fanBoxB ×ˢ Set.Icc (-fanBoxB) fanBoxB) uv := by
  have hΔpos := fanDelta_pos m hm hqr
  have hCd_pos := ctl.cd_pos
  have hε1 := ctl.eps_lt_one
  have hσ_le := ctl.sigma_le
  have hcross_R := ctl.cross_res
  have hcross_dU := ctl.cross_du
  have hcross_dV := ctl.cross_dv
  let δ_grad : ℝ := 1 / (46080 * Cd * (fanDelta m q r) ^ 11 * 160 * (3 * (m : ℝ)) + 1)
  have hε_grad : ε < δ_grad := ctl.eps_grad
  -- The chart derivatives split into an active contribution and two tail sums.
  let F : ℝ × ℝ → ℝ := fun uv => slabDensity (fanSlab m hm ε) (fanPt m ε c q r uv.1 uv.2)
  have hcontF : Continuous F := by
    dsimp only [F]
    unfold slabDensity fanPt fanW fanZ
    refine continuous_finsetSum _ fun i _ => ?_
    fun_prop
  have hderiv_u : ∀ u v : ℝ, HasDerivAt (fun t => F (t, v))
      (∑ c' : Fin 3, ∑ k : Fin m,
        -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
          dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtU m ε c q r)) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2)) u := by
    intro u v
    have hcongr : (fun t => F (t, v)) = fun t =>
        ∑ c' : Fin 3, ∑ k : Fin m,
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r t v)) ^ 2) := by
      funext t
      dsimp only [F]
      unfold slabDensity
      exact sum_fanSlab_eq m hm ε (fun s => Real.exp (-(1 / 2 : ℝ) * (normProj s (fanPt m ε c q r t v)) ^ 2))
    rw [hcongr]
    refine HasDerivAt.fun_sum fun c' _ => HasDerivAt.fun_sum fun k _ => ?_
    have h1 := (((hasDerivAt_normProj_fanPt_u m hε0.ne' c q r (fanSlabCF m ε c' k) u v).pow 2).const_mul (-(1 / 2 : ℝ))).exp
    convert h1 using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hderiv_v : ∀ u v : ℝ, HasDerivAt (fun t => F (u, t))
      (∑ c' : Fin 3, ∑ k : Fin m,
        -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
          dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtV m ε c q r)) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2)) v := by
    intro u v
    have hcongr : (fun t => F (u, t)) = fun t =>
        ∑ c' : Fin 3, ∑ k : Fin m,
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u t)) ^ 2) := by
      funext t
      dsimp only [F]
      unfold slabDensity
      exact sum_fanSlab_eq m hm ε (fun s => Real.exp (-(1 / 2 : ℝ) * (normProj s (fanPt m ε c q r u t)) ^ 2))
    rw [hcongr]
    refine HasDerivAt.fun_sum fun c' _ => HasDerivAt.fun_sum fun k _ => ?_
    have h1 := (((hasDerivAt_normProj_fanPt_v m hε0.ne' c q r (fanSlabCF m ε c' k) u v).pow 2).const_mul (-(1 / 2 : ℝ))).exp
    convert h1 using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  -- Helper: bound on inactive same-family gradient contribution
  have hinact_grad_u : ∀ u v : ℝ, |u| ≤ fanBoxB → |v| ≤ fanBoxB →
      |∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
        -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
          dirProj (fanSlabCF m ε c k) (0, 0) (fanPtU m ε c q r)) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)| ≤ 1 / 40 := by
    intro u v hu hv
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
        |-(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
          dirProj (fanSlabCF m ε c k) (0, 0) (fanPtU m ε c q r)) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)| ≤
        (1 / 200 : ℝ) * (1 / (fanScale m q r k) ^ 8) := by
      intro k hk
      have ⟨hkq, hkr⟩ := (Finset.mem_filter.mp hk).2
      have hsc1 : 1 ≤ fanScale m q r k := fanScale_ge_one m hm hqr hkq hkr
      have hscpos : 0 < fanScale m q r k := by linarith
      have hR_ge : (47 / 10 : ℝ) * fanScale m q r k ≤
          |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| := by
        rw [normProj_fanSlabCF, same_family_num_fanPt m hm hε0.ne' c hqr k u v,
          abs_div, abs_of_pos (fanSigma_pos m ε k)]
        have hnum := inactive_same_family_lower_bound m hm hqr hkq hkr hu hv
        have hσ := hσ_le k
        calc (47 / 10 : ℝ) * fanScale m q r k
            ≤ ((477 / 100 : ℝ) * fanScale m q r k) / (101 / 100) := by linarith
          _ ≤ _ := div_le_div₀ (by positivity) hnum (fanSigma_pos m ε k) hσ
      have hRpos : 0 < |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| := by linarith
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
        dirProj_fanPtU_same m hm hε0.ne' c hqr k, abs_div, abs_of_pos (fanSigma_pos m ε k)]
      have hd_le : |1 - fanBeta m q r k| / fanSigma m ε k ≤ 2 * fanScale m q r k :=
        le_trans (div_le_self (abs_nonneg _) (fanSigma_ge_one m ε k))
          (fanOneSubBeta_abs_le_two_scale m hm hqr hkq hkr)
      have hexp := abs_mul_exp_neg_half_sq_le hRpos
      have hpow11 : ((47 / 10 : ℝ) * fanScale m q r k) ^ 11 ≤
          |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| ^ 11 :=
        pow_le_pow_left₀ (by positivity) hR_ge 11
      have hexp2 : |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) ≤
          46080 / ((47 / 10 : ℝ) * fanScale m q r k) ^ 11 :=
        le_trans hexp (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow11)
      have hmul : |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| *
          (|1 - fanBeta m q r k| / fanSigma m ε k) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) ≤
          (2 * fanScale m q r k) * (46080 / ((47 / 10 : ℝ) * fanScale m q r k) ^ 11) := by
        have hre : |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| *
            (|1 - fanBeta m q r k| / fanSigma m ε k) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) =
            (|1 - fanBeta m q r k| / fanSigma m ε k) *
            (|normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| *
              Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)) := by ring
        rw [hre]
        exact mul_le_mul hd_le hexp2 (by positivity) (by positivity)
      refine le_trans hmul ?_
      have hconst : (2 * 46080 : ℝ) / (47 / 10 : ℝ) ^ 11 ≤ 1 / 200 := by norm_num
      have hpow_ge : (fanScale m q r k) ^ 8 ≤ (fanScale m q r k) ^ 10 :=
        pow_le_pow_right₀ hsc1 (by omega)
      have hsimp : 2 * fanScale m q r k * (46080 / ((47 / 10 : ℝ) * fanScale m q r k) ^ 11) =
          ((2 * 46080 : ℝ) / (47 / 10 : ℝ) ^ 11) * (1 / (fanScale m q r k) ^ 10) := by
        rw [mul_pow]; field_simp [hscpos.ne']
      rw [hsimp]
      exact mul_le_mul hconst (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_ge)
        (by positivity) (by norm_num)
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r), _
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
            (1 / 200 : ℝ) * (1 / (fanScale m q r k) ^ 8) := Finset.sum_le_sum hterm
      _ = (1 / 200 : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
            (1 / (fanScale m q r k) ^ 8) := by rw [Finset.mul_sum]
      _ ≤ (1 / 200 : ℝ) * 5 := mul_le_mul_of_nonneg_left (sum_inactive_scale_inv_pow_eight m hm hqr) (by norm_num)
      _ = 1 / 40 := by norm_num
  have hinact_grad_v : ∀ u v : ℝ, |u| ≤ fanBoxB → |v| ≤ fanBoxB →
      |∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
        -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
          dirProj (fanSlabCF m ε c k) (0, 0) (fanPtV m ε c q r)) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)| ≤ 1 / 40 := by
    intro u v hu hv
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
        |-(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
          dirProj (fanSlabCF m ε c k) (0, 0) (fanPtV m ε c q r)) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)| ≤
        (1 / 200 : ℝ) * (1 / (fanScale m q r k) ^ 8) := by
      intro k hk
      have ⟨hkq, hkr⟩ := (Finset.mem_filter.mp hk).2
      have hsc1 : 1 ≤ fanScale m q r k := fanScale_ge_one m hm hqr hkq hkr
      have hscpos : 0 < fanScale m q r k := by linarith
      have hR_ge : (47 / 10 : ℝ) * fanScale m q r k ≤
          |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| := by
        rw [normProj_fanSlabCF, same_family_num_fanPt m hm hε0.ne' c hqr k u v,
          abs_div, abs_of_pos (fanSigma_pos m ε k)]
        have hnum := inactive_same_family_lower_bound m hm hqr hkq hkr hu hv
        have hσ := hσ_le k
        calc (47 / 10 : ℝ) * fanScale m q r k
            ≤ ((477 / 100 : ℝ) * fanScale m q r k) / (101 / 100) := by linarith
          _ ≤ _ := div_le_div₀ (by positivity) hnum (fanSigma_pos m ε k) hσ
      have hRpos : 0 < |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| := by linarith
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
        dirProj_fanPtV_same m hm hε0.ne' c hqr k, abs_div, abs_of_pos (fanSigma_pos m ε k)]
      have hd_le : |fanBeta m q r k| / fanSigma m ε k ≤ 2 * fanScale m q r k := by
        have h1 := le_trans (div_le_self (abs_nonneg _) (fanSigma_ge_one m ε k))
          (fanBeta_abs_le_scale m hm hqr hkq hkr)
        linarith
      have hexp := abs_mul_exp_neg_half_sq_le hRpos
      have hpow11 : ((47 / 10 : ℝ) * fanScale m q r k) ^ 11 ≤
          |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| ^ 11 :=
        pow_le_pow_left₀ (by positivity) hR_ge 11
      have hexp2 : |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) ≤
          46080 / ((47 / 10 : ℝ) * fanScale m q r k) ^ 11 :=
        le_trans hexp (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow11)
      have hmul : |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| *
          (|fanBeta m q r k| / fanSigma m ε k) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) ≤
          (2 * fanScale m q r k) * (46080 / ((47 / 10 : ℝ) * fanScale m q r k) ^ 11) := by
        have hre : |normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| *
            (|fanBeta m q r k| / fanSigma m ε k) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) =
            (|fanBeta m q r k| / fanSigma m ε k) *
            (|normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)| *
              Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)) := by ring
        rw [hre]
        exact mul_le_mul hd_le hexp2 (by positivity) (by positivity)
      refine le_trans hmul ?_
      have hconst : (2 * 46080 : ℝ) / (47 / 10 : ℝ) ^ 11 ≤ 1 / 200 := by norm_num
      have hpow_ge : (fanScale m q r k) ^ 8 ≤ (fanScale m q r k) ^ 10 :=
        pow_le_pow_right₀ hsc1 (by omega)
      have hsimp : 2 * fanScale m q r k * (46080 / ((47 / 10 : ℝ) * fanScale m q r k) ^ 11) =
          ((2 * 46080 : ℝ) / (47 / 10 : ℝ) ^ 11) * (1 / (fanScale m q r k) ^ 10) := by
        rw [mul_pow]; field_simp [hscpos.ne']
      rw [hsimp]
      exact mul_le_mul hconst (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_ge)
        (by positivity) (by norm_num)
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r), _
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
            (1 / 200 : ℝ) * (1 / (fanScale m q r k) ^ 8) := Finset.sum_le_sum hterm
      _ = (1 / 200 : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
            (1 / (fanScale m q r k) ^ 8) := by rw [Finset.mul_sum]
      _ ≤ (1 / 200 : ℝ) * 5 := mul_le_mul_of_nonneg_left (sum_inactive_scale_inv_pow_eight m hm hqr) (by norm_num)
      _ = 1 / 40 := by norm_num
  -- Helper: bound on cross-family gradient contribution (both u and v)
  have hcross_grad : ∀ (dir : Pt2), (∀ c' k, |dirProj (fanSlabCF m ε c' k) (0, 0) dir| ≤ Cd / ε) →
      ∀ u v : ℝ, |u| ≤ fanBoxB → |v| ≤ fanBoxB →
      |∑ c' ∈ Finset.univ.filter (fun c' : Fin 3 => c' ≠ c), ∑ k : Fin m,
        -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
          dirProj (fanSlabCF m ε c' k) (0, 0) dir) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2)| ≤ 1 / 80 := by
    intro dir hdir u v hu hv
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ c' ∈ Finset.univ.filter (fun c' : Fin 3 => c' ≠ c),
        |∑ k : Fin m,
          -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
            dirProj (fanSlabCF m ε c' k) (0, 0) dir) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2)| ≤
        (m : ℝ) * (1 / (160 * (3 * (m : ℝ)))) := by
      intro c' hc'
      have hc'ne : c' ≠ c := (Finset.mem_filter.mp hc').2
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hk_le : ∀ k : Fin m,
          |-(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
            dirProj (fanSlabCF m ε c' k) (0, 0) dir) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2)| ≤
          1 / (160 * (3 * (m : ℝ))) := by
        intro k
        have hR := hcross_R u v hu hv c' hc'ne k
        have hRpos : 0 < |normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)| := lt_of_lt_of_le (by positivity) hR
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp := abs_mul_exp_neg_half_sq_le hRpos
        have hpow11 : (1 / (ε * fanDelta m q r)) ^ 11 ≤
            |normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)| ^ 11 :=
          pow_le_pow_left₀ (by positivity) hR 11
        have hexp2 : |normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)| *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2) ≤
            46080 * (ε * fanDelta m q r) ^ 11 := by
          refine le_trans hexp (le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow11) ?_)
          rw [one_div, inv_pow, div_inv_eq_mul]
        have hre : |normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)| *
            |dirProj (fanSlabCF m ε c' k) (0, 0) dir| *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2) =
            |dirProj (fanSlabCF m ε c' k) (0, 0) dir| *
            (|normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)| *
              Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2)) := by ring
        rw [hre]
        have hmul := mul_le_mul (hdir c' k) hexp2 (by positivity) (by positivity)
        refine le_trans hmul ?_
        have hsimp : Cd / ε * (46080 * (ε * fanDelta m q r) ^ 11) =
            ε ^ 10 * (46080 * Cd * (fanDelta m q r) ^ 11) := by
          rw [mul_pow]; field_simp [hε0.ne']
        rw [hsimp]
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        exact fan_small_pow_mul_le hε0 hε1.le (by positivity) (by positivity)
          (by simpa only [δ_grad, mul_assoc] using hε_grad) 9
      calc ∑ k : Fin m, _
          ≤ ∑ _k : Fin m, (1 / (160 * (3 * (m : ℝ)))) := Finset.sum_le_sum fun k _ => hk_le k
        _ = (m : ℝ) * (1 / (160 * (3 * (m : ℝ)))) := by simp
    calc ∑ c' ∈ Finset.univ.filter (fun c' : Fin 3 => c' ≠ c), _
        ≤ ∑ _c' ∈ Finset.univ.filter (fun c' : Fin 3 => c' ≠ c),
            (m : ℝ) * (1 / (160 * (3 * (m : ℝ)))) := Finset.sum_le_sum hterm
      _ = ((Finset.univ.filter (fun c' : Fin 3 => c' ≠ c)).card : ℝ) *
            ((m : ℝ) * (1 / (160 * (3 * (m : ℝ))))) := by simp
      _ ≤ 3 * ((m : ℝ) * (1 / (160 * (3 * (m : ℝ))))) := by
          have hcard : (Finset.univ.filter (fun c' : Fin 3 => c' ≠ c)).card ≤ 3 := by
            calc _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
              _ = 3 := by simp
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ 1 / 80 := by
          have hmpos : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
          field_simp [hmpos]
          norm_num
  -- Active term helper: for t ∈ [-b, -b/2] or [b/2, b], |t|/σ^2 * exp(-(t/σ)^2/2) ≥ 1/20
  have hact_deriv : ∀ (j : Fin m) (t : ℝ), fanBoxB / 2 ≤ |t| → |t| ≤ fanBoxB →
      (1 / 20 : ℝ) ≤ |t| / (fanSigma m ε j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (t / fanSigma m ε j) ^ 2) := by
    intro j t hlo hhi
    have hσ1 : 1 ≤ fanSigma m ε j := fanSigma_ge_one m ε j
    have hσ2 : fanSigma m ε j ≤ 101 / 100 := hσ_le j
    have hts : (t / fanSigma m ε j) ^ 2 ≤ fanBoxB ^ 2 := by
      have h1 : |t / fanSigma m ε j| ≤ fanBoxB := by
        rw [abs_div, abs_of_pos (fanSigma_pos m ε j)]
        exact le_trans (div_le_self (abs_nonneg t) hσ1) hhi
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h2
    have hexp : 1 - (1 / 2 : ℝ) * fanBoxB ^ 2 ≤ Real.exp (-(1 / 2 : ℝ) * (t / fanSigma m ε j) ^ 2) := by
      have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ) * (t / fanSigma m ε j) ^ 2)
      linarith
    have hfrac : (fanBoxB / 2) / (101 / 100 : ℝ) ^ 2 ≤ |t| / (fanSigma m ε j) ^ 2 := by
      exact div_le_div₀ (abs_nonneg t) hlo (by positivity [fanSigma_pos m ε j])
        (pow_le_pow_left₀ (fanSigma_pos m ε j).le hσ2 2)
    have hprod := mul_le_mul hfrac hexp
      (by unfold fanBoxB; norm_num : 0 ≤ 1 - (1 / 2 : ℝ) * fanBoxB ^ 2)
      (by positivity : 0 ≤ |t| / (fanSigma m ε j) ^ 2)
    refine le_trans ?_ hprod
    norm_num [fanBoxB]
  -- Step 2: Apply inward_box_exists_max to F on [-fanBoxB, fanBoxB]^2
  have hbox_max : ∃ uv ∈ Set.Ioo (-fanBoxB) fanBoxB ×ˢ Set.Ioo (-fanBoxB) fanBoxB,
      IsMaxOn F (Set.Icc (-fanBoxB) fanBoxB ×ˢ Set.Icc (-fanBoxB) fanBoxB) uv := by
    refine inward_box_exists_max (b := fanBoxB) (η := fanBoxB / 2)
      (by unfold fanBoxB; norm_num) (by unfold fanBoxB; norm_num) (by unfold fanBoxB; norm_num)
      hcontF ?_ ?_ ?_ ?_
    · -- hxlo: v ∈ [-b, b], u ∈ (-b, -b/2) => 0 < deriv F_u
      intro v hv u hu
      rw [(hderiv_u u v).deriv]
      have hu_abs : |u| ≤ fanBoxB := abs_le.mpr ⟨hu.1.le, by unfold fanBoxB at *; linarith [hu.2]⟩
      have hv_abs : |v| ≤ fanBoxB := abs_le.mpr hv
      have hsplit_c : ∑ c' : Fin 3, ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2) =
          (∑ k : Fin m,
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)) +
          (∑ c' ∈ Finset.univ.filter (fun c' : Fin 3 => c' ≠ c), ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
        congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase, Finset.mem_filter]
      rw [hsplit_c]
      have hsplit_k : ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) =
          (-(normProj (fanSlabCF m ε c q) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c q) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c q) (fanPt m ε c q r u v)) ^ 2)) +
          (-(normProj (fanSlabCF m ε c r) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c r) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c r) (fanPt m ε c q r u v)) ^ 2)) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)) := by
        have hqne : r ≠ q := fun h => by subst h; exact lt_irrefl _ hqr
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ r⟩), add_assoc]
        congr 1; congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [hsplit_k]
      have hβq : fanBeta m q r q = 0 := by unfold fanBeta; simp
      have hβr : fanBeta m q r r = 1 := by unfold fanBeta; exact div_self hΔpos.ne'
      have hRq : normProj (fanSlabCF m ε c q) (fanPt m ε c q r u v) = u / fanSigma m ε q := by
        rw [normProj_fanSlabCF, same_family_num_fanPt m hm hε0.ne' c hqr q u v, hβq]; ring
      have hduq : dirProj (fanSlabCF m ε c q) (0, 0) (fanPtU m ε c q r) = 1 / fanSigma m ε q := by
        rw [dirProj_fanPtU_same m hm hε0.ne' c hqr q, hβq]; ring
      have hdur : dirProj (fanSlabCF m ε c r) (0, 0) (fanPtU m ε c q r) = 0 := by
        rw [dirProj_fanPtU_same m hm hε0.ne' c hqr r, hβr]; ring
      rw [hRq, hduq, hdur, mul_zero, neg_zero, zero_mul, add_zero]
      have hact := hact_deriv q u (by rw [abs_of_neg (by unfold fanBoxB at *; linarith [hu.2])]; linarith [hu.2]) hu_abs
      have hu_neg : |u| = -u := abs_of_neg (by unfold fanBoxB at *; linarith [hu.2])
      rw [hu_neg] at hact
      have hact_eq : -(u / fanSigma m ε q * (1 / fanSigma m ε q)) *
          Real.exp (-(1 / 2 : ℝ) * (u / fanSigma m ε q) ^ 2) =
          -u / (fanSigma m ε q) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (u / fanSigma m ε q) ^ 2) := by ring
      rw [hact_eq]
      have hin := (abs_le.mp (hinact_grad_u u v hu_abs hv_abs)).1
      have hcr := (abs_le.mp (hcross_grad (fanPtU m ε c q r) hcross_dU u v hu_abs hv_abs)).1
      linarith
    · -- hxhi: v ∈ [-b, b], u ∈ (b/2, b) => deriv F_u < 0
      intro v hv u hu
      rw [(hderiv_u u v).deriv]
      have hu_abs : |u| ≤ fanBoxB := abs_le.mpr ⟨by unfold fanBoxB at *; linarith [hu.1], hu.2.le⟩
      have hv_abs : |v| ≤ fanBoxB := abs_le.mpr hv
      have hsplit_c : ∑ c' : Fin 3, ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2) =
          (∑ k : Fin m,
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)) +
          (∑ c' ∈ Finset.univ.filter (fun c' : Fin 3 => c' ≠ c), ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
        congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase, Finset.mem_filter]
      rw [hsplit_c]
      have hsplit_k : ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) =
          (-(normProj (fanSlabCF m ε c q) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c q) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c q) (fanPt m ε c q r u v)) ^ 2)) +
          (-(normProj (fanSlabCF m ε c r) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c r) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c r) (fanPt m ε c q r u v)) ^ 2)) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtU m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)) := by
        have hqne : r ≠ q := fun h => by subst h; exact lt_irrefl _ hqr
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ r⟩), add_assoc]
        congr 1; congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [hsplit_k]
      have hβq : fanBeta m q r q = 0 := by unfold fanBeta; simp
      have hβr : fanBeta m q r r = 1 := by unfold fanBeta; exact div_self hΔpos.ne'
      have hRq : normProj (fanSlabCF m ε c q) (fanPt m ε c q r u v) = u / fanSigma m ε q := by
        rw [normProj_fanSlabCF, same_family_num_fanPt m hm hε0.ne' c hqr q u v, hβq]; ring
      have hduq : dirProj (fanSlabCF m ε c q) (0, 0) (fanPtU m ε c q r) = 1 / fanSigma m ε q := by
        rw [dirProj_fanPtU_same m hm hε0.ne' c hqr q, hβq]; ring
      have hdur : dirProj (fanSlabCF m ε c r) (0, 0) (fanPtU m ε c q r) = 0 := by
        rw [dirProj_fanPtU_same m hm hε0.ne' c hqr r, hβr]; ring
      rw [hRq, hduq, hdur, mul_zero, neg_zero, zero_mul, add_zero]
      have hact := hact_deriv q u (by rw [abs_of_pos (by unfold fanBoxB at *; linarith [hu.1])]; linarith [hu.1]) hu_abs
      have hu_pos : |u| = u := abs_of_pos (by unfold fanBoxB at *; linarith [hu.1])
      rw [hu_pos] at hact
      have hact_eq : -(u / fanSigma m ε q * (1 / fanSigma m ε q)) *
          Real.exp (-(1 / 2 : ℝ) * (u / fanSigma m ε q) ^ 2) =
          -(u / (fanSigma m ε q) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (u / fanSigma m ε q) ^ 2)) := by ring
      rw [hact_eq]
      have hin := (abs_le.mp (hinact_grad_u u v hu_abs hv_abs)).2
      have hcr := (abs_le.mp (hcross_grad (fanPtU m ε c q r) hcross_dU u v hu_abs hv_abs)).2
      linarith
    · -- hylo: u ∈ [-b, b], v ∈ (-b, -b/2) => 0 < deriv F_v
      intro u hu v hv
      rw [(hderiv_v u v).deriv]
      have hu_abs : |u| ≤ fanBoxB := abs_le.mpr hu
      have hv_abs : |v| ≤ fanBoxB := abs_le.mpr ⟨hv.1.le, by unfold fanBoxB at *; linarith [hv.2]⟩
      have hsplit_c : ∑ c' : Fin 3, ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2) =
          (∑ k : Fin m,
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)) +
          (∑ c' ∈ Finset.univ.filter (fun c' : Fin 3 => c' ≠ c), ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
        congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase, Finset.mem_filter]
      rw [hsplit_c]
      have hsplit_k : ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) =
          (-(normProj (fanSlabCF m ε c q) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c q) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c q) (fanPt m ε c q r u v)) ^ 2)) +
          (-(normProj (fanSlabCF m ε c r) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c r) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c r) (fanPt m ε c q r u v)) ^ 2)) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)) := by
        have hqne : r ≠ q := fun h => by subst h; exact lt_irrefl _ hqr
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ r⟩), add_assoc]
        congr 1; congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [hsplit_k]
      have hβq : fanBeta m q r q = 0 := by unfold fanBeta; simp
      have hβr : fanBeta m q r r = 1 := by unfold fanBeta; exact div_self hΔpos.ne'
      have hRr : normProj (fanSlabCF m ε c r) (fanPt m ε c q r u v) = v / fanSigma m ε r := by
        rw [normProj_fanSlabCF, same_family_num_fanPt m hm hε0.ne' c hqr r u v, hβr]; ring
      have hdvq : dirProj (fanSlabCF m ε c q) (0, 0) (fanPtV m ε c q r) = 0 := by
        rw [dirProj_fanPtV_same m hm hε0.ne' c hqr q, hβq]; ring
      have hdvr : dirProj (fanSlabCF m ε c r) (0, 0) (fanPtV m ε c q r) = 1 / fanSigma m ε r := by
        rw [dirProj_fanPtV_same m hm hε0.ne' c hqr r, hβr]
      rw [hRr, hdvq, hdvr, mul_zero, neg_zero, zero_mul, zero_add]
      have hact := hact_deriv r v (by rw [abs_of_neg (by unfold fanBoxB at *; linarith [hv.2])]; linarith [hv.2]) hv_abs
      have hv_neg : |v| = -v := abs_of_neg (by unfold fanBoxB at *; linarith [hv.2])
      rw [hv_neg] at hact
      have hact_eq : -(v / fanSigma m ε r * (1 / fanSigma m ε r)) *
          Real.exp (-(1 / 2 : ℝ) * (v / fanSigma m ε r) ^ 2) =
          -v / (fanSigma m ε r) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (v / fanSigma m ε r) ^ 2) := by ring
      rw [hact_eq]
      have hin := (abs_le.mp (hinact_grad_v u v hu_abs hv_abs)).1
      have hcr := (abs_le.mp (hcross_grad (fanPtV m ε c q r) hcross_dV u v hu_abs hv_abs)).1
      linarith
    · -- hyhi: u ∈ [-b, b], v ∈ (b/2, b) => deriv F_v < 0
      intro u hu v hv
      rw [(hderiv_v u v).deriv]
      have hu_abs : |u| ≤ fanBoxB := abs_le.mpr hu
      have hv_abs : |v| ≤ fanBoxB := abs_le.mpr ⟨by unfold fanBoxB at *; linarith [hv.1], hv.2.le⟩
      have hsplit_c : ∑ c' : Fin 3, ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2) =
          (∑ k : Fin m,
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)) +
          (∑ c' ∈ Finset.univ.filter (fun c' : Fin 3 => c' ≠ c), ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c' k) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) (fanPt m ε c q r u v)) ^ 2)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
        congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase, Finset.mem_filter]
      rw [hsplit_c]
      have hsplit_k : ∑ k : Fin m,
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2) =
          (-(normProj (fanSlabCF m ε c q) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c q) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c q) (fanPt m ε c q r u v)) ^ 2)) +
          (-(normProj (fanSlabCF m ε c r) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c r) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c r) (fanPt m ε c q r u v)) ^ 2)) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
            -(normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v) *
              dirProj (fanSlabCF m ε c k) (0, 0) (fanPtV m ε c q r)) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) (fanPt m ε c q r u v)) ^ 2)) := by
        have hqne : r ≠ q := fun h => by subst h; exact lt_irrefl _ hqr
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ r⟩), add_assoc]
        congr 1; congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [hsplit_k]
      have hβq : fanBeta m q r q = 0 := by unfold fanBeta; simp
      have hβr : fanBeta m q r r = 1 := by unfold fanBeta; exact div_self hΔpos.ne'
      have hRr : normProj (fanSlabCF m ε c r) (fanPt m ε c q r u v) = v / fanSigma m ε r := by
        rw [normProj_fanSlabCF, same_family_num_fanPt m hm hε0.ne' c hqr r u v, hβr]; ring
      have hdvq : dirProj (fanSlabCF m ε c q) (0, 0) (fanPtV m ε c q r) = 0 := by
        rw [dirProj_fanPtV_same m hm hε0.ne' c hqr q, hβq]; ring
      have hdvr : dirProj (fanSlabCF m ε c r) (0, 0) (fanPtV m ε c q r) = 1 / fanSigma m ε r := by
        rw [dirProj_fanPtV_same m hm hε0.ne' c hqr r, hβr]
      rw [hRr, hdvq, hdvr, mul_zero, neg_zero, zero_mul, zero_add]
      have hact := hact_deriv r v (by rw [abs_of_pos (by unfold fanBoxB at *; linarith [hv.1])]; linarith [hv.1]) hv_abs
      have hv_pos : |v| = v := abs_of_pos (by unfold fanBoxB at *; linarith [hv.1])
      rw [hv_pos] at hact
      have hact_eq : -(v / fanSigma m ε r * (1 / fanSigma m ε r)) *
          Real.exp (-(1 / 2 : ℝ) * (v / fanSigma m ε r) ^ 2) =
          -(v / (fanSigma m ε r) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (v / fanSigma m ε r) ^ 2)) := by ring
      rw [hact_eq]
      have hin := (abs_le.mp (hinact_grad_v u v hu_abs hv_abs)).2
      have hcr := (abs_le.mp (hcross_grad (fanPtV m ε c q r) hcross_dV u v hu_abs hv_abs)).2
      linarith
  exact hbox_max

set_option maxHeartbeats 400000 in
private lemma exists_mode_disk_for_triple (m : ℕ) (hm : 0 < m)
    (c : Fin 3) (q r : Fin m) (hqr : q.1 < r.1) (R_core : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ p : Pt2, ∃ rf cf : ℝ, 0 < rf ∧ 0 < cf ∧
        (∀ y ∈ closedDisk p rf,
          |famN c y + ε * fanAlpha m q * famT c y - famOffset m c q| ≤ fanBoxB ∧
          |famN c y + ε * fanAlpha m r * famT c y - famOffset m c r| ≤ fanBoxB) ∧
        (∀ y ∈ closedDisk p rf, ∀ c' : Fin 3, c' ≠ c → ∀ k : Fin m,
          fanBoxB < |famN c' y + ε * fanAlpha m k * famT c' y - famOffset m c' k|) ∧
        IsStronglyConcaveOn (slabDensity (fanSlab m hm ε)) (closedDisk p rf) cf ∧
        (∀ y : Pt2, distSq y p = rf ^ 2 →
          slabDensity (fanSlab m hm ε) y < slabDensity (fanSlab m hm ε) p) ∧
        R_core + rf < Real.sqrt (distSq p (0, 0)) := by
  obtain ⟨Cd, δ, hδpos, hctl⟩ := exists_fan_box_control m hm c q r hqr R_core
  refine ⟨δ, hδpos, ?_⟩
  intro ε hε0 hεδ
  have ctl := hctl ε hε0 hεδ
  have hΔpos := fanDelta_pos m hm hqr
  have hCd_pos := ctl.cd_pos
  have hε1 := ctl.eps_lt_one
  have hσ_le := ctl.sigma_le
  have hZ_lo := ctl.z_lo
  have hcross_num := ctl.cross_num
  have hcross_R := ctl.cross_res
  have hcross_dU := ctl.cross_du
  have hcross_dV := ctl.cross_dv
  let δ_cross2 : ℝ := 1 / (2 * fanDelta m q r * (fanBoxB + 1))
  let δ_hess : ℝ := 1 / (92160 * Cd ^ 2 * (fanDelta m q r) ^ 10 * 4 * (3 * (m : ℝ)) + 1)
  let δ_esc : ℝ := 5 / (fanDelta m q r * (|R_core| + 2))
  have hε_c2 : ε < δ_cross2 := ctl.eps_cross
  have hε_hess : ε < δ_hess := ctl.eps_hess
  have hε_esc : ε < δ_esc := ctl.eps_escape
  let F := fanChartDensity m hm ε c q r
  obtain ⟨⟨u₀, v₀⟩, huv₀_int, huv₀_max⟩ := fan_chart_interior_max m hm c q r hqr hε0 ctl
  let p : Pt2 := fanPt m ε c q r u₀ v₀
  let margin : ℝ := min (min (fanBoxB - u₀) (u₀ + fanBoxB)) (min (fanBoxB - v₀) (v₀ + fanBoxB))
  have hmargin_pos : 0 < margin := by
    have hu1 : -fanBoxB < u₀ := huv₀_int.1.1
    have hu2 : u₀ < fanBoxB := huv₀_int.1.2
    have hv1 : -fanBoxB < v₀ := huv₀_int.2.1
    have hv2 : v₀ < fanBoxB := huv₀_int.2.2
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  let rf : ℝ := min 1 (margin / (2 * (1 + ε * fanAlpha m r)))
  have hrf_pos : 0 < rf := lt_min (by norm_num) (div_pos hmargin_pos (by positivity [fanAlpha_pos m hm r]))
  have hrf_le1 : rf ≤ 1 := min_le_left _ _
  -- Jacobian pullback constant: distSq x y ≤ Cjac * (du^2 + dv^2)
  let Cjac : ℝ := 2 * (1 + 2 * (fanAlpha m q / fanDelta m q r) ^ 2) + 2 / (ε * fanDelta m q r) ^ 2
  have hCjac_pos : 0 < Cjac := by positivity
  let cf : ℝ := 1 / (4 * Cjac)
  have hcf_pos : 0 < cf := by positivity
  -- Disk lies inside box
  have hdisk_box : ∀ y ∈ closedDisk p rf,
      |famN c y + ε * fanAlpha m q * famT c y - famOffset m c q| ≤ fanBoxB ∧
      |famN c y + ε * fanAlpha m r * famT c y - famOffset m c r| ≤ fanBoxB := by
    intro y hy
    have hdist_le : Real.sqrt (distSq y p) ≤ rf := by
      rw [Real.sqrt_le_left hrf_pos.le]; exact hy
    have hlin : ∀ j : Fin m, |(famN c y + ε * fanAlpha m j * famT c y - famOffset m c j) -
        (famN c p + ε * fanAlpha m j * famT c p - famOffset m c j)| ≤
        (1 + ε * fanAlpha m j) * Real.sqrt (distSq y p) := by
      intro j
      have hdiff : (famN c y + ε * fanAlpha m j * famT c y - famOffset m c j) -
          (famN c p + ε * fanAlpha m j * famT c p - famOffset m c j) =
          famN c (y.1 - p.1, y.2 - p.2) + ε * fanAlpha m j * famT c (y.1 - p.1, y.2 - p.2) := by
        unfold famN famT; ring
      rw [hdiff]
      have hNT_sq : (famN c (y.1 - p.1, y.2 - p.2)) ^ 2 + (famT c (y.1 - p.1, y.2 - p.2)) ^ 2 =
          distSq y p := by
        unfold famN famT distSq
        have hsc := Real.cos_sq_add_sin_sq (famAngle c)
        linear_combination ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) * hsc
      have hN_le : |famN c (y.1 - p.1, y.2 - p.2)| ≤ Real.sqrt (distSq y p) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (famT c (y.1 - p.1, y.2 - p.2))])
      have hT_le : |famT c (y.1 - p.1, y.2 - p.2)| ≤ Real.sqrt (distSq y p) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (famN c (y.1 - p.1, y.2 - p.2))])
      calc |famN c (y.1 - p.1, y.2 - p.2) + ε * fanAlpha m j * famT c (y.1 - p.1, y.2 - p.2)|
          ≤ |famN c (y.1 - p.1, y.2 - p.2)| + |ε * fanAlpha m j * famT c (y.1 - p.1, y.2 - p.2)| :=
            abs_add_le _ _
        _ = |famN c (y.1 - p.1, y.2 - p.2)| + ε * fanAlpha m j * |famT c (y.1 - p.1, y.2 - p.2)| := by
            rw [abs_mul, abs_of_pos (mul_pos hε0 (fanAlpha_pos m hm j))]
        _ ≤ Real.sqrt (distSq y p) + ε * fanAlpha m j * Real.sqrt (distSq y p) := by
            nlinarith [mul_pos hε0 (fanAlpha_pos m hm j)]
        _ = (1 + ε * fanAlpha m j) * Real.sqrt (distSq y p) := by ring
    have hpu : famN c p + ε * fanAlpha m q * famT c p - famOffset m c q = u₀ := by
      dsimp only [p]
      rw [same_family_num_fanPt m hm hε0.ne' c hqr q u₀ v₀]
      have hβq : fanBeta m q r q = 0 := by unfold fanBeta; simp
      rw [hβq]; ring
    have hpv : famN c p + ε * fanAlpha m r * famT c p - famOffset m c r = v₀ := by
      dsimp only [p]
      rw [same_family_num_fanPt m hm hε0.ne' c hqr r u₀ v₀]
      have hβr : fanBeta m q r r = 1 := by unfold fanBeta; exact div_self hΔpos.ne'
      rw [hβr]; ring
    have hrf_m : (1 + ε * fanAlpha m r) * rf ≤ margin / 2 := by
      have h1 : rf ≤ margin / (2 * (1 + ε * fanAlpha m r)) := min_le_right _ _
      have hpos : 0 < 1 + ε * fanAlpha m r := by positivity [fanAlpha_pos m hm r]
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      field_simp [hpos.ne'] at h2 ⊢
      linarith
    have hαqr : fanAlpha m q ≤ fanAlpha m r := (fanAlpha_strictMono m hm hqr).le
    have hdu : |(famN c y + ε * fanAlpha m q * famT c y - famOffset m c q) - u₀| ≤ margin / 2 := by
      rw [← hpu]
      calc _ ≤ (1 + ε * fanAlpha m q) * Real.sqrt (distSq y p) := hlin q
        _ ≤ (1 + ε * fanAlpha m r) * rf := mul_le_mul (by nlinarith) hdist_le (Real.sqrt_nonneg _) (by positivity [fanAlpha_pos m hm r])
        _ ≤ margin / 2 := hrf_m
    have hdv : |(famN c y + ε * fanAlpha m r * famT c y - famOffset m c r) - v₀| ≤ margin / 2 := by
      rw [← hpv]
      calc _ ≤ (1 + ε * fanAlpha m r) * Real.sqrt (distSq y p) := hlin r
        _ ≤ (1 + ε * fanAlpha m r) * rf := mul_le_mul_of_nonneg_left hdist_le (by positivity [fanAlpha_pos m hm r])
        _ ≤ margin / 2 := hrf_m
    have hm1 : margin ≤ fanBoxB - u₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hm2 : margin ≤ u₀ + fanBoxB := le_trans (min_le_left _ _) (min_le_right _ _)
    have hm3 : margin ≤ fanBoxB - v₀ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm4 : margin ≤ v₀ + fanBoxB := le_trans (min_le_right _ _) (min_le_right _ _)
    constructor
    · rw [abs_le]; have := abs_le.mp hdu; constructor <;> linarith
    · rw [abs_le]; have := abs_le.mp hdv; constructor <;> linarith
  -- Cross-family separation on disk
  have hdisk_cross : ∀ y ∈ closedDisk p rf, ∀ c' : Fin 3, c' ≠ c → ∀ k : Fin m,
      fanBoxB < |famN c' y + ε * fanAlpha m k * famT c' y - famOffset m c' k| := by
    intro y hy c' hc' k
    obtain ⟨hu, hv⟩ := hdisk_box y hy
    let uy := famN c y + ε * fanAlpha m q * famT c y - famOffset m c q
    let vy := famN c y + ε * fanAlpha m r * famT c y - famOffset m c r
    have hy_eq : fanPt m ε c q r uy vy = y := fanPt_of_uv m hm hε0.ne' c hqr y
    rw [← hy_eq]
    have hnum := hcross_num uy vy hu hv c' hc' k
    have hbig : fanBoxB < 2 / (ε * fanDelta m q r) := by
      rw [lt_div_iff₀ (mul_pos hε0 hΔpos)]
      have hpos : 0 < 2 * fanDelta m q r * (fanBoxB + 1) := by unfold fanBoxB; positivity
      have h1 := (lt_div_iff₀ hpos).mp (show ε < 1 / (2 * fanDelta m q r * (fanBoxB + 1)) from hε_c2)
      have h2 := mul_pos hε0 hΔpos
      unfold fanBoxB at h1 ⊢
      nlinarith only [h1, h2]
    exact hbig.trans_le hnum
  -- Step 3: Strong concavity on closedDisk p rf
  have hconc : IsStronglyConcaveOn (slabDensity (fanSlab m hm ε)) (closedDisk p rf) cf := by
    refine slab_strongly_concave_of_seg_deriv2_bound (fanSlab m hm ε) p hcf_pos ?_
    intro x y hx hy t ht
    let z := segPt x y t
    have hz_disk : z ∈ closedDisk p rf := seg_mem_closedDisk hx hy ht.1.le ht.2.le
    obtain ⟨hzu, hzv⟩ := hdisk_box z hz_disk
    let uz := famN c z + ε * fanAlpha m q * famT c z - famOffset m c q
    let vz := famN c z + ε * fanAlpha m r * famT c z - famOffset m c r
    have hz_eq : fanPt m ε c q r uz vz = z := fanPt_of_uv m hm hε0.ne' c hqr z
    let hu : ℝ := famN c (y.1 - x.1, y.2 - x.2) + ε * fanAlpha m q * famT c (y.1 - x.1, y.2 - x.2)
    let hv : ℝ := famN c (y.1 - x.1, y.2 - x.2) + ε * fanAlpha m r * famT c (y.1 - x.1, y.2 - x.2)
    -- Rewrite sum over Fin (3*m) as sum over c' and k
    rw [sum_fanSlab_eq m hm ε (fun s => ((normProj s z) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj s z) ^ 2) * (dirProj s x y) ^ 2)]
    -- Split c' = c and c' ≠ c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    -- Express dirProj s x y in terms of hu, hv
    have hdir_lin : ∀ s : Slab2D,
        dirProj s x y = hu * dirProj s (0, 0) (fanPtU m ε c q r) +
          hv * dirProj s (0, 0) (fanPtV m ε c q r) := by
      intro s
      let ux := famN c x + ε * fanAlpha m q * famT c x - famOffset m c q
      let vx := famN c x + ε * fanAlpha m r * famT c x - famOffset m c r
      let uy := famN c y + ε * fanAlpha m q * famT c y - famOffset m c q
      let vy := famN c y + ε * fanAlpha m r * famT c y - famOffset m c r
      have hx_eq : fanPt m ε c q r ux vx = x := fanPt_of_uv m hm hε0.ne' c hqr x
      have hy_eq : fanPt m ε c q r uy vy = y := fanPt_of_uv m hm hε0.ne' c hqr y
      have hdu : uy - ux = hu := by dsimp only [ux, uy, hu]; unfold famN famT; ring
      have hdv : vy - vx = hv := by dsimp only [vx, vy, hv]; unfold famN famT; ring
      have hsub := fanPt_sub m hε0.ne' c q r ux vx uy vy
      rw [hx_eq, hy_eq, hdu, hdv] at hsub
      unfold dirProj
      rw [hsub.1, hsub.2]
      ring
    -- Same-family part: active (≤ -3/4 (hu^2 + hv^2)) + inactive (≤ 1/4 (hu^2 + hv^2))
    have hsame_le : ∑ k : Fin m, ((normProj (fanSlabCF m ε c k) z) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) z) ^ 2) *
        (dirProj (fanSlabCF m ε c k) x y) ^ 2 ≤ -(1 / 2 : ℝ) * (hu ^ 2 + hv ^ 2) := by
      have hqne : r ≠ q := fun h => by subst h; exact lt_irrefl _ hqr
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ r⟩)]
      have hβq : fanBeta m q r q = 0 := by unfold fanBeta; simp
      have hβr : fanBeta m q r r = 1 := by unfold fanBeta; exact div_self hΔpos.ne'
      have hact_hess : ∀ (j : Fin m) (t : ℝ), |t| ≤ fanBoxB →
          ((t / fanSigma m ε j) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * (t / fanSigma m ε j) ^ 2) *
            (1 / fanSigma m ε j) ^ 2 ≤ -(3 / 4 : ℝ) := by
        intro j t ht
        have hσ1 : 1 ≤ fanSigma m ε j := fanSigma_ge_one m ε j
        have hσ2 : fanSigma m ε j ≤ 101 / 100 := hσ_le j
        have hts : (t / fanSigma m ε j) ^ 2 ≤ fanBoxB ^ 2 := by
          have h1 : |t / fanSigma m ε j| ≤ fanBoxB := by
            rw [abs_div, abs_of_pos (fanSigma_pos m ε j)]
            exact le_trans (div_le_self (abs_nonneg t) hσ1) ht
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs] at h2
        have hexp : 1 - (1 / 2 : ℝ) * fanBoxB ^ 2 ≤ Real.exp (-(1 / 2 : ℝ) * (t / fanSigma m ε j) ^ 2) := by
          have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ) * (t / fanSigma m ε j) ^ 2)
          linarith
        have hinv : (1 / (101 / 100 : ℝ)) ^ 2 ≤ (1 / fanSigma m ε j) ^ 2 := by
          have h1 : 1 / (101 / 100 : ℝ) ≤ 1 / fanSigma m ε j :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) hσ2
          exact pow_le_pow_left₀ (by norm_num) h1 2
        have hneg : (t / fanSigma m ε j) ^ 2 - 1 ≤ fanBoxB ^ 2 - 1 := by linarith
        have hprod1 : (1 - fanBoxB ^ 2) * (1 - (1 / 2 : ℝ) * fanBoxB ^ 2) * (1 / (101 / 100 : ℝ)) ^ 2 ≤
            (1 - (t / fanSigma m ε j) ^ 2) * Real.exp (-(1 / 2 : ℝ) * (t / fanSigma m ε j) ^ 2) *
              (1 / fanSigma m ε j) ^ 2 := by
          have hA : 1 - fanBoxB ^ 2 ≤ 1 - (t / fanSigma m ε j) ^ 2 := by linarith
          have hB1 : 0 ≤ 1 - fanBoxB ^ 2 := by unfold fanBoxB; norm_num
          have hC1 : 0 ≤ 1 - (1 / 2 : ℝ) * fanBoxB ^ 2 := by unfold fanBoxB; norm_num
          exact mul_le_mul (mul_le_mul hA hexp hC1 (by linarith)) hinv (by norm_num)
            (mul_nonneg (by linarith) (Real.exp_pos _).le)
        unfold fanBoxB at hprod1
        linarith
      have hterm_q : ((normProj (fanSlabCF m ε c q) z) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c q) z) ^ 2) *
          (dirProj (fanSlabCF m ε c q) x y) ^ 2 ≤ -(3 / 4 : ℝ) * hu ^ 2 := by
        rw [← hz_eq, normProj_fanSlabCF, same_family_num_fanPt m hm hε0.ne' c hqr q uz vz, hβq,
            hdir_lin, dirProj_fanPtU_same m hm hε0.ne' c hqr q, dirProj_fanPtV_same m hm hε0.ne' c hqr q, hβq]
        have hsimp1 : ((1 - 0) * uz + 0 * vz + fanL * (((q.1 : ℝ) - (q.1 : ℝ)) + ((r.1 : ℝ) - (q.1 : ℝ)) * 0)) / fanSigma m ε q =
            uz / fanSigma m ε q := by ring
        have hsimp2 : (hu * ((1 - 0) / fanSigma m ε q) + hv * (0 / fanSigma m ε q)) ^ 2 =
            (1 / fanSigma m ε q) ^ 2 * hu ^ 2 := by ring
        rw [hsimp1, hsimp2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hact_hess q uz hzu) (sq_nonneg hu)
      have hterm_r : ((normProj (fanSlabCF m ε c r) z) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c r) z) ^ 2) *
          (dirProj (fanSlabCF m ε c r) x y) ^ 2 ≤ -(3 / 4 : ℝ) * hv ^ 2 := by
        rw [← hz_eq, normProj_fanSlabCF, same_family_num_fanPt m hm hε0.ne' c hqr r uz vz, hβr,
            hdir_lin, dirProj_fanPtU_same m hm hε0.ne' c hqr r, dirProj_fanPtV_same m hm hε0.ne' c hqr r, hβr]
        have hsimp1 : ((1 - 1) * uz + 1 * vz + fanL * (((q.1 : ℝ) - (r.1 : ℝ)) + ((r.1 : ℝ) - (q.1 : ℝ)) * 1)) / fanSigma m ε r =
            vz / fanSigma m ε r := by ring
        have hsimp2 : (hu * ((1 - 1) / fanSigma m ε r) + hv * (1 / fanSigma m ε r)) ^ 2 =
            (1 / fanSigma m ε r) ^ 2 * hv ^ 2 := by ring
        rw [hsimp1, hsimp2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hact_hess r vz hzv) (sq_nonneg hv)
      have hinact_hess : ∑ k ∈ (Finset.univ.erase q).erase r,
          ((normProj (fanSlabCF m ε c k) z) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) z) ^ 2) *
          (dirProj (fanSlabCF m ε c k) x y) ^ 2 ≤ (1 / 4 : ℝ) * (hu ^ 2 + hv ^ 2) := by
        have hfilt : (Finset.univ.erase q).erase r = Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r) := by
          ext k; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
        rw [hfilt]
        have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
            ((normProj (fanSlabCF m ε c k) z) ^ 2 - 1) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) z) ^ 2) *
            (dirProj (fanSlabCF m ε c k) x y) ^ 2 ≤
            (1 / 20 : ℝ) * (1 / (fanScale m q r k) ^ 8) * (hu ^ 2 + hv ^ 2) := by
          intro k hk
          have ⟨hkq, hkr⟩ := (Finset.mem_filter.mp hk).2
          have hsc1 : 1 ≤ fanScale m q r k := fanScale_ge_one m hm hqr hkq hkr
          have hscpos : 0 < fanScale m q r k := by linarith
          have hR_ge : (47 / 10 : ℝ) * fanScale m q r k ≤ |normProj (fanSlabCF m ε c k) z| := by
            rw [← hz_eq, normProj_fanSlabCF, same_family_num_fanPt m hm hε0.ne' c hqr k uz vz,
              abs_div, abs_of_pos (fanSigma_pos m ε k)]
            have hnum := inactive_same_family_lower_bound m hm hqr hkq hkr hzu hzv
            calc (47 / 10 : ℝ) * fanScale m q r k
                ≤ ((477 / 100 : ℝ) * fanScale m q r k) / (101 / 100) := by linarith
              _ ≤ _ := div_le_div₀ (by positivity) hnum (fanSigma_pos m ε k) (hσ_le k)
          have hRpos : 0 < |normProj (fanSlabCF m ε c k) z| := by linarith
          have hdrop1 : ((normProj (fanSlabCF m ε c k) z) ^ 2 - 1) *
              Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) z) ^ 2) ≤
              (normProj (fanSlabCF m ε c k) z) ^ 2 *
              Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) z) ^ 2) := by
            nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) z) ^ 2)]
          have hexp := le_trans hdrop1 (sq_mul_exp_neg_half_sq_le hRpos)
          have hpow10 : ((47 / 10 : ℝ) * fanScale m q r k) ^ 10 ≤ |normProj (fanSlabCF m ε c k) z| ^ 10 :=
            pow_le_pow_left₀ (by positivity) hR_ge 10
          have hexp2 : ((normProj (fanSlabCF m ε c k) z) ^ 2 - 1) *
              Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) z) ^ 2) ≤
              46080 / ((47 / 10 : ℝ) * fanScale m q r k) ^ 10 :=
            le_trans hexp (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow10)
          have hdir_sq : (dirProj (fanSlabCF m ε c k) x y) ^ 2 ≤
              5 * (fanScale m q r k) ^ 2 * (hu ^ 2 + hv ^ 2) := by
            rw [hdir_lin, dirProj_fanPtU_same m hm hε0.ne' c hqr k, dirProj_fanPtV_same m hm hε0.ne' c hqr k]
            refine (fan_linear_sq_le _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
            have ha : |(1 - fanBeta m q r k) / fanSigma m ε k| ≤ 2 * fanScale m q r k := by
              rw [abs_div, abs_of_pos (fanSigma_pos m ε k)]
              exact (div_le_self (abs_nonneg _) (fanSigma_ge_one m ε k)).trans
                (fanOneSubBeta_abs_le_two_scale m hm hqr hkq hkr)
            have hb : |fanBeta m q r k / fanSigma m ε k| ≤ fanScale m q r k := by
              rw [abs_div, abs_of_pos (fanSigma_pos m ε k)]
              exact (div_le_self (abs_nonneg _) (fanSigma_ge_one m ε k)).trans
                (fanBeta_abs_le_scale m hm hqr hkq hkr)
            have ha2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
            have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
            rw [sq_abs] at ha2 hb2
            nlinarith only [ha2, hb2]
          have hmul : ((normProj (fanSlabCF m ε c k) z) ^ 2 - 1) *
              Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c k) z) ^ 2) *
              (dirProj (fanSlabCF m ε c k) x y) ^ 2 ≤
              (46080 / ((47 / 10 : ℝ) * fanScale m q r k) ^ 10) *
              (5 * (fanScale m q r k) ^ 2 * (hu ^ 2 + hv ^ 2)) := by
            have h1 := mul_le_mul_of_nonneg_right hexp2 (sq_nonneg (dirProj (fanSlabCF m ε c k) x y))
            have h2 := mul_le_mul_of_nonneg_left hdir_sq (by positivity : 0 ≤ 46080 / ((47 / 10 : ℝ) * fanScale m q r k) ^ 10)
            linarith
          refine le_trans hmul ?_
          have hconst : (46080 * 5 : ℝ) / (47 / 10 : ℝ) ^ 10 ≤ 1 / 20 := by norm_num
          have hsimp : 46080 / ((47 / 10 : ℝ) * fanScale m q r k) ^ 10 *
              (5 * (fanScale m q r k) ^ 2 * (hu ^ 2 + hv ^ 2)) =
              ((46080 * 5 : ℝ) / (47 / 10 : ℝ) ^ 10) * (1 / (fanScale m q r k) ^ 8) * (hu ^ 2 + hv ^ 2) := by
            rw [mul_pow]; field_simp [hscpos.ne'] <;> ring
          rw [hsimp]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r), _
            ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
                (1 / 20 : ℝ) * (1 / (fanScale m q r k) ^ 8) * (hu ^ 2 + hv ^ 2) := Finset.sum_le_sum hterm
          _ = (1 / 20 : ℝ) * (∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≠ q ∧ k ≠ r),
                1 / (fanScale m q r k) ^ 8) * (hu ^ 2 + hv ^ 2) := by
              simp only [Finset.mul_sum, Finset.sum_mul]
          _ ≤ (1 / 20 : ℝ) * 5 * (hu ^ 2 + hv ^ 2) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (sum_inactive_scale_inv_pow_eight m hm hqr) (by norm_num))
                (by positivity)
          _ = (1 / 4 : ℝ) * (hu ^ 2 + hv ^ 2) := by ring
      linarith
    -- Cross-family Hessian part: ≤ 1/4 * (hu^2 + hv^2)
    have hcross_hess : ∑ c' ∈ Finset.univ.erase c, ∑ k : Fin m,
        ((normProj (fanSlabCF m ε c' k) z) ^ 2 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) z) ^ 2) *
        (dirProj (fanSlabCF m ε c' k) x y) ^ 2 ≤ (1 / 4 : ℝ) * (hu ^ 2 + hv ^ 2) := by
      have hterm : ∀ c' ∈ Finset.univ.erase c, ∀ k : Fin m,
          ((normProj (fanSlabCF m ε c' k) z) ^ 2 - 1) *
          Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) z) ^ 2) *
          (dirProj (fanSlabCF m ε c' k) x y) ^ 2 ≤
          (1 / (4 * (3 * (m : ℝ)))) * (hu ^ 2 + hv ^ 2) := by
        intro c' hc' k
        have hc'ne : c' ≠ c := (Finset.mem_erase.mp hc').1
        have hR : 1 / (ε * fanDelta m q r) ≤ |normProj (fanSlabCF m ε c' k) z| := by
          rw [← hz_eq]; exact hcross_R uz vz hzu hzv c' hc'ne k
        have hRpos : 0 < |normProj (fanSlabCF m ε c' k) z| := lt_of_lt_of_le (by positivity) hR
        have hdrop1 : ((normProj (fanSlabCF m ε c' k) z) ^ 2 - 1) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) z) ^ 2) ≤
            46080 * (ε * fanDelta m q r) ^ 10 := by
          have h1 : ((normProj (fanSlabCF m ε c' k) z) ^ 2 - 1) *
              Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) z) ^ 2) ≤
              (normProj (fanSlabCF m ε c' k) z) ^ 2 *
              Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) z) ^ 2) := by
            nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) z) ^ 2)]
          have hpow10 : (1 / (ε * fanDelta m q r)) ^ 10 ≤ |normProj (fanSlabCF m ε c' k) z| ^ 10 :=
            pow_le_pow_left₀ (by positivity) hR 10
          refine le_trans h1 (le_trans (sq_mul_exp_neg_half_sq_le hRpos)
            (le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow10) ?_))
          rw [one_div, inv_pow, div_inv_eq_mul]
        have hdir_sq : (dirProj (fanSlabCF m ε c' k) x y) ^ 2 ≤ 2 * (Cd / ε) ^ 2 * (hu ^ 2 + hv ^ 2) := by
          rw [hdir_lin]
          refine (fan_linear_sq_le _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have ha := pow_le_pow_left₀ (abs_nonneg _) (hcross_dU c' k) 2
          have hb := pow_le_pow_left₀ (abs_nonneg _) (hcross_dV c' k) 2
          rw [sq_abs] at ha hb
          linarith only [ha, hb]
        have hmul : ((normProj (fanSlabCF m ε c' k) z) ^ 2 - 1) *
            Real.exp (-(1 / 2 : ℝ) * (normProj (fanSlabCF m ε c' k) z) ^ 2) *
            (dirProj (fanSlabCF m ε c' k) x y) ^ 2 ≤
            (46080 * (ε * fanDelta m q r) ^ 10) * (2 * (Cd / ε) ^ 2 * (hu ^ 2 + hv ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_right hdrop1 (sq_nonneg (dirProj (fanSlabCF m ε c' k) x y))
          have h2 := mul_le_mul_of_nonneg_left hdir_sq (by positivity : 0 ≤ 46080 * (ε * fanDelta m q r) ^ 10)
          linarith
        refine le_trans hmul ?_
        have hsimp : 46080 * (ε * fanDelta m q r) ^ 10 * (2 * (Cd / ε) ^ 2 * (hu ^ 2 + hv ^ 2)) =
            (ε ^ 8 * (92160 * Cd ^ 2 * (fanDelta m q r) ^ 10)) * (hu ^ 2 + hv ^ 2) := by
          rw [mul_pow, div_pow]; field_simp [hε0.ne'] <;> ring
        rw [hsimp]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        exact fan_small_pow_mul_le hε0 hε1.le (by positivity) (by positivity)
          (by simpa only [δ_hess, mul_assoc] using hε_hess) 7
      calc ∑ c' ∈ Finset.univ.erase c, ∑ k : Fin m, _
          ≤ ∑ _c' ∈ Finset.univ.erase c, ∑ _k : Fin m, (1 / (4 * (3 * (m : ℝ)))) * (hu ^ 2 + hv ^ 2) :=
            Finset.sum_le_sum fun c' hc' => Finset.sum_le_sum fun k _ => hterm c' hc' k
        _ = ((Finset.univ.erase c).card : ℝ) * ((m : ℝ) * ((1 / (4 * (3 * (m : ℝ)))) * (hu ^ 2 + hv ^ 2))) := by
            simp [Finset.sum_const]
        _ ≤ 3 * ((m : ℝ) * ((1 / (4 * (3 * (m : ℝ)))) * (hu ^ 2 + hv ^ 2))) := by
            have hcard : (Finset.univ.erase c).card ≤ 3 := by
              calc _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
                _ = 3 := by simp
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (1 / 4 : ℝ) * (hu ^ 2 + hv ^ 2) := by
            have hmpos : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
            field_simp [hmpos]
    -- Pullback: distSq x y ≤ Cjac * (hu^2 + hv^2)
    have hpull : distSq x y ≤ Cjac * (hu ^ 2 + hv ^ 2) := by
      have hNT_sq : (famN c (y.1 - x.1, y.2 - x.2)) ^ 2 + (famT c (y.1 - x.1, y.2 - x.2)) ^ 2 =
          distSq x y := by
        unfold famN famT distSq
        have hsc := Real.cos_sq_add_sin_sq (famAngle c)
        linear_combination ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) * hsc
      have hgap : hv - hu = (ε * fanDelta m q r) * famT c (y.1 - x.1, y.2 - x.2) := by
        dsimp only [hu, hv, fanDelta]
        ring
      have hT_eq : famT c (y.1 - x.1, y.2 - x.2) = (hv - hu) / (ε * fanDelta m q r) := by
        apply (eq_div_iff (mul_ne_zero hε0.ne' hΔpos.ne')).2
        rw [hgap, mul_comm]
      have hN_eq : famN c (y.1 - x.1, y.2 - x.2) = hu - (fanAlpha m q / fanDelta m q r) * (hv - hu) := by
        rw [hgap]
        dsimp only [hu]
        field_simp [hΔpos.ne'] <;> ring
      rw [← hNT_sq, hT_eq, hN_eq]
      have hsq1 : (hv - hu) ^ 2 ≤ 2 * (hu ^ 2 + hv ^ 2) := by
        nlinarith only [sq_nonneg (hu + hv)]
      have hsq2 : (hu - (fanAlpha m q / fanDelta m q r) * (hv - hu)) ^ 2 ≤
          2 * hu ^ 2 + 2 * (fanAlpha m q / fanDelta m q r) ^ 2 * (hv - hu) ^ 2 := by
        nlinarith only [sq_nonneg (hu + (fanAlpha m q / fanDelta m q r) * (hv - hu))]
      have hT_sq : ((hv - hu) / (ε * fanDelta m q r)) ^ 2 ≤ (2 / (ε * fanDelta m q r) ^ 2) * (hu ^ 2 + hv ^ 2) := by
        rw [div_pow]
        have : (hv - hu) ^ 2 / (ε * fanDelta m q r) ^ 2 = (1 / (ε * fanDelta m q r) ^ 2) * (hv - hu) ^ 2 := by ring
        rw [this]
        have h2 := mul_le_mul_of_nonneg_left hsq1 (by positivity : 0 ≤ 1 / (ε * fanDelta m q r) ^ 2)
        have h2' : (1 / (ε * fanDelta m q r) ^ 2) * (2 * (hu ^ 2 + hv ^ 2)) =
            (2 / (ε * fanDelta m q r) ^ 2) * (hu ^ 2 + hv ^ 2) := by ring
        linarith only [h2, h2']
      have hN_mul := mul_le_mul_of_nonneg_left hsq1
        (by positivity : 0 ≤ 2 * (fanAlpha m q / fanDelta m q r) ^ 2)
      dsimp only [Cjac]
      nlinarith only [hsq2, hN_mul, hT_sq, sq_nonneg hv]
    have htotal : -(1 / 4 : ℝ) * (hu ^ 2 + hv ^ 2) ≤ -cf * distSq x y := by
      dsimp only [cf]
      have h1 := mul_le_mul_of_nonneg_left hpull (by positivity : 0 ≤ 1 / (4 * Cjac))
      have h2 : 1 / (4 * Cjac) * (Cjac * (hu ^ 2 + hv ^ 2)) = (1 / 4 : ℝ) * (hu ^ 2 + hv ^ 2) := by
        field_simp [hCjac_pos.ne']
      linarith only [h1, h2]
    linarith only [hsame_le, hcross_hess, htotal]
  -- Step 4: Strict boundary drop from box maximality + strong concavity
  have hbdy : ∀ y : Pt2, distSq y p = rf ^ 2 →
      slabDensity (fanSlab m hm ε) y < slabDensity (fanSlab m hm ε) p := by
    intro y hy
    have hy_disk : y ∈ closedDisk p rf := le_of_eq hy
    let mid : Pt2 := segPt p y (1 / 2)
    have hmid_disk : mid ∈ closedDisk p rf :=
      seg_mem_closedDisk (center_mem_closedDisk p rf) hy_disk (by norm_num) (by norm_num)
    obtain ⟨hmu, hmv⟩ := hdisk_box mid hmid_disk
    let um := famN c mid + ε * fanAlpha m q * famT c mid - famOffset m c q
    let vm := famN c mid + ε * fanAlpha m r * famT c mid - famOffset m c r
    have hmid_eq : fanPt m ε c q r um vm = mid := fanPt_of_uv m hm hε0.ne' c hqr mid
    have hmid_le : slabDensity (fanSlab m hm ε) mid ≤ slabDensity (fanSlab m hm ε) p := by
      have hmem : (um, vm) ∈ Set.Icc (-fanBoxB) fanBoxB ×ˢ Set.Icc (-fanBoxB) fanBoxB :=
        ⟨abs_le.mp hmu, abs_le.mp hmv⟩
      have hm := huv₀_max hmem
      change slabDensity (fanSlab m _ ε) (fanPt m ε c q r um vm) ≤
        slabDensity (fanSlab m _ ε) p at hm
      rwa [hmid_eq] at hm
    have hsc := hconc.2 p (center_mem_closedDisk p rf) y hy_disk (1 / 2) (by norm_num) (by norm_num)
    have hdist : distSq p y = rf ^ 2 := by rw [distSq_comm]; exact hy
    rw [hdist] at hsc
    dsimp only [mid, segPt] at hmid_le
    have hrf_curv := mul_pos hcf_pos (sq_pos_of_pos hrf_pos)
    nlinarith only [hsc, hmid_le, hrf_curv]
  -- Step 5: Escape from core ball
  have hesc : R_core + rf < Real.sqrt (distSq p (0, 0)) := by
    dsimp only [p]
    rw [distSq_fanPt_origin]
    have hu₀_abs : |u₀| ≤ fanBoxB := abs_le.mpr ⟨huv₀_int.1.1.le, huv₀_int.1.2.le⟩
    have hv₀_abs : |v₀| ≤ fanBoxB := abs_le.mpr ⟨huv₀_int.2.1.le, huv₀_int.2.2.le⟩
    have hzlo := hZ_lo u₀ v₀ hu₀_abs hv₀_abs
    have h1 : 5 / (ε * fanDelta m q r) ≤ fanZ m q r u₀ v₀ / ε := by
      rw [show 5 / (ε * fanDelta m q r) = (5 / fanDelta m q r) / ε by ring]
      exact div_le_div_of_nonneg_right hzlo hε0.le
    have h2 : |R_core| + 2 < 5 / (ε * fanDelta m q r) := by
      rw [lt_div_iff₀ (mul_pos hε0 hΔpos)]
      have hpos : 0 < fanDelta m q r * (|R_core| + 2) := by positivity
      have h1 := (lt_div_iff₀ hpos).mp
        (show ε < 5 / (fanDelta m q r * (|R_core| + 2)) from hε_esc)
      convert h1 using 1 <;> ring
    have h3 : R_core + rf < fanZ m q r u₀ v₀ / ε := by
      have := le_abs_self R_core
      linarith
    have h4 : fanZ m q r u₀ v₀ / ε ≤ Real.sqrt ((fanW m c q r u₀ v₀) ^ 2 + (fanZ m q r u₀ v₀ / ε) ^ 2) := by
      calc fanZ m q r u₀ v₀ / ε = Real.sqrt ((fanZ m q r u₀ v₀ / ε) ^ 2) := by
            exact (Real.sqrt_sq (by linarith only [h1, show 0 < 5 / (ε * fanDelta m q r) by positivity])).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    exact h3.trans_le h4
  exact ⟨p, rf, cf, hrf_pos, hcf_pos, hdisk_box, hdisk_cross, hconc, hbdy, hesc⟩

/-! ### Stage 4: Indexing All `3 * Nat.choose m 2` Same-Family Mode Disks -/

/-- The `3 * Nat.choose m 2` same-family ordered pairs `(c, q, r)` with `q < r`. -/
def fanTriples (m : ℕ) : Finset (Fin 3 × Fin m × Fin m) :=
  Finset.univ.filter (fun t => t.2.1.1 < t.2.2.1)

lemma fanTriples_card (m : ℕ) : (fanTriples m).card = 3 * Nat.choose m 2 := by
  have hpair : (Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 < p.2.1)).card = Nat.choose m 2 := by
    have heq : (Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 < p.2.1)).card =
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
        have hne : p.1 ≠ p.2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hne⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hlt1 : p₁.1.1 < p₁.2.1 := (Finset.mem_filter.mp hp₁).2
        have hlt2 : p₂.1.1 < p₂.2.1 := (Finset.mem_filter.mp hp₂).2
        have h1mem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
        have h2mem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
        rcases h1mem with h1 | h1 <;> rcases h2mem with h2 | h2
        · exfalso; rw [h1, h2] at hlt1; exact lt_irrefl _ hlt1
        · exact Prod.ext h1 h2
        · exfalso; rw [h1, h2] at hlt1; omega
        · exfalso; rw [h1, h2] at hlt1; exact lt_irrefl _ hlt1
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hprod : fanTriples m =
      (Finset.univ : Finset (Fin 3)) ×ˢ Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 < p.2.1) := by
    ext ⟨c, q, r⟩
    simp [fanTriples]
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, hpair]

private lemma disks_disjoint_of_disjoint_sets {p₁ p₂ : Pt2} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : ∀ y : Pt2, ¬(y ∈ closedDisk p₁ r₁ ∧ y ∈ closedDisk p₂ r₂)) :
    (r₁ + r₂) ^ 2 < distSq p₁ p₂ := by
  by_contra hle
  push Not at hle
  let t : ℝ := r₁ / (r₁ + r₂)
  let y : Pt2 := segPt p₁ p₂ t
  have hsum_pos : 0 < r₁ + r₂ := by linarith
  have ht1 : 1 - t = r₂ / (r₁ + r₂) := by dsimp only [t]; field_simp [hsum_pos.ne']; ring
  have hy1 : y ∈ closedDisk p₁ r₁ := by
    show distSq (segPt p₁ p₂ t) p₁ ≤ r₁ ^ 2
    rw [show segPt p₁ p₂ t = ((1 - t) * p₁.1 + t * p₂.1, (1 - t) * p₁.2 + t * p₂.2) from rfl,
        distSq_seg_eq, (distSq_eq_zero p₁ p₁).mpr rfl, distSq_comm p₂ p₁]
    have heq : (1 - t) * 0 + t * distSq p₁ p₂ - t * (1 - t) * distSq p₁ p₂ = t ^ 2 * distSq p₁ p₂ := by ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg t)
    have ht2 : t ^ 2 * (r₁ + r₂) ^ 2 = r₁ ^ 2 := by dsimp only [t]; field_simp [hsum_pos.ne']
    linarith
  have hy2 : y ∈ closedDisk p₂ r₂ := by
    show distSq (segPt p₁ p₂ t) p₂ ≤ r₂ ^ 2
    rw [show segPt p₁ p₂ t = ((1 - t) * p₁.1 + t * p₂.1, (1 - t) * p₁.2 + t * p₂.2) from rfl,
        distSq_seg_eq, (distSq_eq_zero p₂ p₂).mpr rfl]
    have heq : (1 - t) * distSq p₁ p₂ + t * 0 - t * (1 - t) * distSq p₁ p₂ = (1 - t) ^ 2 * distSq p₁ p₂ := by ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg (1 - t))
    have ht2 : (1 - t) ^ 2 * (r₁ + r₂) ^ 2 = r₂ ^ 2 := by rw [ht1]; field_simp [hsum_pos.ne']
    linarith
  exact hdisj y ⟨hy1, hy2⟩

/-- Main theorem: for any `m > 0` and `R_core : ℝ`, there exists `δ₂ > 0` such that for all
`0 < ε < δ₂`, the normalized-offset arctan fan `fanSlab m hm ε` has `3 * Nat.choose m 2`
pairwise disjoint, strongly concave same-family mode disks with strict boundary drop,
all disjoint from `closedDisk (0, 0) R_core`. -/
theorem fanSlab_same_family_mode_disks (m : ℕ) (hm : 0 < m) (R_core : ℝ) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ ε : ℝ, 0 < ε → ε < δ₂ →
      ∃ (p_f : Fin (3 * Nat.choose m 2) → Pt2)
        (r_f c_f : Fin (3 * Nat.choose m 2) → ℝ),
        (∀ j, 0 < r_f j) ∧
        (∀ j, 0 < c_f j) ∧
        (∀ j, IsStronglyConcaveOn (slabDensity (fanSlab m hm ε)) (closedDisk (p_f j) (r_f j)) (c_f j)) ∧
        (∀ j, ∀ y : Pt2, distSq y (p_f j) = (r_f j) ^ 2 →
          slabDensity (fanSlab m hm ε) y < slabDensity (fanSlab m hm ε) (p_f j)) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → (r_f j₁ + r_f j₂) ^ 2 < distSq (p_f j₁) (p_f j₂)) ∧
        (∀ j, R_core + r_f j < Real.sqrt (distSq (p_f j) (0, 0))) := by
  classical
  let T := fanTriples m
  have hcard : Fintype.card T = 3 * Nat.choose m 2 := by
    rw [Fintype.card_coe]; exact fanTriples_card m
  let e : Fin (3 * Nat.choose m 2) ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  have hper : ∀ t : T, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ p : Pt2, ∃ rf cf : ℝ, 0 < rf ∧ 0 < cf ∧
        (∀ y ∈ closedDisk p rf,
          |famN t.1.1 y + ε * fanAlpha m t.1.2.1 * famT t.1.1 y - famOffset m t.1.1 t.1.2.1| ≤ fanBoxB ∧
          |famN t.1.1 y + ε * fanAlpha m t.1.2.2 * famT t.1.1 y - famOffset m t.1.1 t.1.2.2| ≤ fanBoxB) ∧
        (∀ y ∈ closedDisk p rf, ∀ c' : Fin 3, c' ≠ t.1.1 → ∀ k : Fin m,
          fanBoxB < |famN c' y + ε * fanAlpha m k * famT c' y - famOffset m c' k|) ∧
        IsStronglyConcaveOn (slabDensity (fanSlab m hm ε)) (closedDisk p rf) cf ∧
        (∀ y : Pt2, distSq y p = rf ^ 2 →
          slabDensity (fanSlab m hm ε) y < slabDensity (fanSlab m hm ε) p) ∧
        R_core + rf < Real.sqrt (distSq p (0, 0)) := fun t =>
    exists_mode_disk_for_triple m hm t.1.1 t.1.2.1 t.1.2.2 (Finset.mem_filter.mp t.2).2 R_core
  choose δ_t hδ_t_pos hδ_t_spec using hper
  by_cases hTne : T.Nonempty
  · have huniv_ne : (Finset.univ : Finset T).Nonempty := by
      obtain ⟨x, hx⟩ := hTne
      exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    let δ_min : ℝ := (Finset.univ : Finset T).inf' huniv_ne δ_t
    have hδ_min_pos : 0 < δ_min := by
      rw [Finset.lt_inf'_iff]
      intro t _
      exact hδ_t_pos t
    refine ⟨δ_min, hδ_min_pos, ?_⟩
    intro ε hε0 hεδ
    have hspec : ∀ j : Fin (3 * Nat.choose m 2),
        ∃ p : Pt2, ∃ rf cf : ℝ, 0 < rf ∧ 0 < cf ∧
          (∀ y ∈ closedDisk p rf,
            |famN (e j).1.1 y + ε * fanAlpha m (e j).1.2.1 * famT (e j).1.1 y - famOffset m (e j).1.1 (e j).1.2.1| ≤ fanBoxB ∧
            |famN (e j).1.1 y + ε * fanAlpha m (e j).1.2.2 * famT (e j).1.1 y - famOffset m (e j).1.1 (e j).1.2.2| ≤ fanBoxB) ∧
          (∀ y ∈ closedDisk p rf, ∀ c' : Fin 3, c' ≠ (e j).1.1 → ∀ k : Fin m,
            fanBoxB < |famN c' y + ε * fanAlpha m k * famT c' y - famOffset m c' k|) ∧
          IsStronglyConcaveOn (slabDensity (fanSlab m hm ε)) (closedDisk p rf) cf ∧
          (∀ y : Pt2, distSq y p = rf ^ 2 →
            slabDensity (fanSlab m hm ε) y < slabDensity (fanSlab m hm ε) p) ∧
          R_core + rf < Real.sqrt (distSq p (0, 0)) := by
      intro j
      exact hδ_t_spec (e j) ε hε0 (lt_of_lt_of_le hεδ (Finset.inf'_le _ (Finset.mem_univ (e j))))
    choose p_f r_f c_f hr_f hc_f hbox_f hcross_f hconc_f hbdy_f hesc_f using hspec
    refine ⟨p_f, r_f, c_f, hr_f, hc_f, hconc_f, hbdy_f, ?_, hesc_f⟩
    intro j₁ j₂ hne
    refine disks_disjoint_of_disjoint_sets (hr_f j₁) (hr_f j₂) ?_
    intro y ⟨hy₁, hy₂⟩
    have hteq : (e j₁).1 ≠ (e j₂).1 := fun h => hne (e.injective (Subtype.ext h))
    by_cases hc : (e j₁).1.1 = (e j₂).1.1
    · -- Same family, different (q, r) pair
      let c := (e j₁).1.1
      let q₁ := (e j₁).1.2.1
      let r₁ := (e j₁).1.2.2
      let q₂ := (e j₂).1.2.1
      let r₂ := (e j₂).1.2.2
      have hqr₁ : q₁.1 < r₁.1 := (Finset.mem_filter.mp (e j₁).2).2
      have hqr₂ : q₂.1 < r₂.1 := (Finset.mem_filter.mp (e j₂).2).2
      have hpair_ne : (q₁, r₁) ≠ (q₂, r₂) := fun h => hteq (Prod.ext hc h)
      have hex_k : ∃ k : Fin m, (k = q₂ ∨ k = r₂) ∧ k ≠ q₁ ∧ k ≠ r₁ := by
        by_cases h1 : q₂ ≠ q₁ ∧ q₂ ≠ r₁
        · exact ⟨q₂, Or.inl rfl, h1.1, h1.2⟩
        · by_cases h2 : r₂ ≠ q₁ ∧ r₂ ≠ r₁
          · exact ⟨r₂, Or.inr rfl, h2.1, h2.2⟩
          · exfalso
            push Not at h1 h2
            rcases eq_or_ne q₂ q₁ with hq21 | hq21
            · rcases eq_or_ne r₂ q₁ with hr21 | hr21
              · rw [hq21, hr21] at hqr₂; exact lt_irrefl _ hqr₂
              · exact hpair_ne (Prod.ext hq21.symm (h2 hr21).symm)
            · have hq2r1 : q₂ = r₁ := h1 hq21
              rcases eq_or_ne r₂ q₁ with hr21 | hr21
              · rw [hq2r1, hr21] at hqr₂; omega
              · have hr2r1 : r₂ = r₁ := h2 hr21
                rw [hq2r1, hr2r1] at hqr₂; exact lt_irrefl _ hqr₂
      obtain ⟨k, hk_mem, hkq₁, hkr₁⟩ := hex_k
      obtain ⟨hu₁, hv₁⟩ := hbox_f j₁ y hy₁
      obtain ⟨hu₂, hv₂⟩ := hbox_f j₂ y hy₂
      have hk_le : |famN c y + ε * fanAlpha m k * famT c y - famOffset m c k| ≤ fanBoxB := by
        rcases hk_mem with rfl | rfl
        · simpa [c, hc] using hu₂
        · simpa [c, hc] using hv₂
      let uy := famN c y + ε * fanAlpha m q₁ * famT c y - famOffset m c q₁
      let vy := famN c y + ε * fanAlpha m r₁ * famT c y - famOffset m c r₁
      have hy_eq : fanPt m ε c q₁ r₁ uy vy = y := fanPt_of_uv m hm hε0.ne' c hqr₁ y
      have hk_ge : (477 / 100 : ℝ) * fanScale m q₁ r₁ k ≤
          |famN c y + ε * fanAlpha m k * famT c y - famOffset m c k| := by
        rw [← hy_eq, same_family_num_fanPt m hm hε0.ne' c hqr₁ k uy vy]
        exact inactive_same_family_lower_bound m hm hqr₁ hkq₁ hkr₁ hu₁ hv₁
      have hsc1 : 1 ≤ fanScale m q₁ r₁ k := fanScale_ge_one m hm hqr₁ hkq₁ hkr₁
      unfold fanBoxB at hk_le
      linarith
    · -- Different families
      have hcr := hcross_f j₁ y hy₁ (e j₂).1.1 (Ne.symm hc) (e j₂).1.2.1
      have hbx := (hbox_f j₂ y hy₂).1
      linarith
  · -- T is empty (m = 1, so 3 * choose m 2 = 0)
    have hzero : 3 * Nat.choose m 2 = 0 := by
      rw [← fanTriples_card]
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hTne)
    refine ⟨1, by norm_num, fun _ _ _ => ?_⟩
    refine ⟨fun _ => (0, 0), fun _ => 1, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
      ?_, ?_, ?_, ?_⟩ <;> intro j <;> exfalso <;> have := j.2 <;> omega

end GmmModes
