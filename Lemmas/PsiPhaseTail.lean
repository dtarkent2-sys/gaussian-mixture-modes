module

public import Mathlib
public import Lemmas.PsiSqMono
public import Lemmas.PsiSqAnti

@[expose] public section

set_option autoImplicit false

open Finset

private noncomputable def psiR (u : ℝ) : ℝ := (u ^ 2 - 1) * Real.exp (-(u ^ 2) / 2)

private lemma psiR_neg (u : ℝ) : psiR (-u) = psiR u := by
  unfold psiR
  rw [neg_sq]

private lemma natAbs_cast_real (j : ℤ) : ((j.natAbs : ℕ) : ℝ) = |(j:ℝ)| := by
  set n : ℕ := j.natAbs with hn
  have h : j = ((n:ℕ) : ℤ) ∨ j = -(((n:ℕ) : ℤ)) := by
    have h0 := Int.natAbs_eq j
    rwa [← hn] at h0
  rcases h with h | h
  · have h' : (j:ℝ) = ((n:ℕ) : ℝ) := by rw [h]; push_cast; ring
    rw [h']
    exact (abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ))).symm
  · have h' : (j:ℝ) = -((n:ℕ) : ℝ) := by rw [h]; push_cast; ring
    rw [h', abs_neg]
    exact (abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ))).symm

private lemma exp_neg_le_inv_psum {x S : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hS : S ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) (hSpos : 0 < S) :
    Real.exp (-x) ≤ S⁻¹ := by
  have hexp : S ≤ Real.exp x := le_trans hS (Real.sum_le_exp_of_nonneg hx n)
  rw [Real.exp_neg]
  exact inv_anti₀ hSpos hexp

private lemma psi_le_of_sq {u y S r : ℝ} (hu : u ^ 2 = 2 * y) (hy : 0 ≤ y) {n : ℕ}
    (hS : S ≤ ∑ i ∈ Finset.range n, y ^ i / (i.factorial : ℝ)) (hSpos : 0 < S)
    (hy1 : 0 ≤ 2 * y - 1) (hr : (2 * y - 1) / S ≤ r) : psiR u ≤ r := by
  have harg : -(u ^ 2) / 2 = -y := by rw [hu]; ring
  have hexp : Real.exp (-y) ≤ S⁻¹ := exp_neg_le_inv_psum hy hS hSpos
  calc psiR u = (2 * y - 1) * Real.exp (-y) := by unfold psiR; rw [harg, hu]
    _ ≤ (2 * y - 1) * S⁻¹ := mul_le_mul_of_nonneg_left hexp hy1
    _ = (2 * y - 1) / S := by rw [div_eq_mul_inv]
    _ ≤ r := hr

private lemma psi_9_5 : psiR ((9:ℝ)/5) ≤ 4436/10000 := by
  exact psi_le_of_sq (u := (9:ℝ)/5) (y := 81/50) (S := 505/100) (r := 4436/10000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_19_10 : psiR ((19:ℝ)/10) ≤ 4293/10000 := by
  exact psi_le_of_sq (u := (19:ℝ)/10) (y := 361/200) (S := 60798/10000) (r := 4293/10000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_2 : psiR (2:ℝ) ≤ 4066/10000 := by
  exact psi_le_of_sq (u := (2:ℝ)) (y := 2) (S := 738/100) (r := 4066/10000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_11_5 : psiR ((11:ℝ)/5) ≤ 3417/10000 := by
  exact psi_le_of_sq (u := (11:ℝ)/5) (y := 121/50) (S := 1124/100) (r := 3417/10000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_12_5 : psiR ((12:ℝ)/5) ≤ 2673/10000 := by
  exact psi_le_of_sq (u := (12:ℝ)/5) (y := 72/25) (S := 1781/100) (r := 2673/10000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_27_10 : psiR ((27:ℝ)/10) ≤ 1644/10000 := by
  exact psi_le_of_sq (u := (27:ℝ)/10) (y := 729/200) (S := 3827/100) (r := 1644/10000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_3 : psiR (3:ℝ) ≤ 889/10000 := by
  exact psi_le_of_sq (u := (3:ℝ)) (y := 9/2) (S := 90) (r := 889/10000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_16_5 : psiR ((16:ℝ)/5) ≤ 554/10000 := by
  exact psi_le_of_sq (u := (16:ℝ)/5) (y := 128/25) (S := 167) (r := 554/10000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_17_5 : psiR ((17:ℝ)/5) ≤ 327/10000 := by
  exact psi_le_of_sq (u := (17:ℝ)/5) (y := 289/50) (S := 323) (r := 327/10000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_7_2 : psiR ((7:ℝ)/2) ≤ 247/10000 := by
  exact psi_le_of_sq (u := (7:ℝ)/2) (y := 49/8) (S := 456) (r := 247/10000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_18_5 : psiR ((18:ℝ)/5) ≤ 184/10000 := by
  exact psi_le_of_sq (u := (18:ℝ)/5) (y := 162/25) (S := 651) (r := 184/10000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_27_5 : psiR ((27:ℝ)/5) ≤ 22/1000000 := by
  exact psi_le_of_sq (u := (27:ℝ)/5) (y := 729/50) (S := 1312000) (r := 22/1000000)
    (by norm_num) (by norm_num) (n := 16)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num) (by norm_num)

private lemma psi_peak (u : ℝ) (hu : 0 ≤ u) : psiR u ≤ 447/1000 := by
  have hsq3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : psiR (Real.sqrt 3) ≤ 447/1000 := by
    have hx0 : (0:ℝ) ≤ 3/2 := by norm_num
    have hS : (4478/1000:ℝ) ≤ ∑ i ∈ Finset.range 16, ((3/2:ℝ) ^ i / (i.factorial : ℝ)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hpos : (0:ℝ) < 4478/1000 := by norm_num
    have hexp : Real.exp (-(3/2:ℝ)) ≤ (4478/1000:ℝ)⁻¹ := exp_neg_le_inv_psum hx0 hS hpos
    have harg : -((Real.sqrt 3)^2)/2 = -(3/2:ℝ) := by rw [hsq3]; norm_num
    have hpoly : (Real.sqrt 3)^2 - 1 = (2:ℝ) := by rw [hsq3]; norm_num
    have heqp : psiR (Real.sqrt 3) = 2 * Real.exp (-(3/2:ℝ)) := by
      unfold psiR
      rw [harg, hpoly]
    rw [heqp]
    have hmul : (2:ℝ) * Real.exp (-(3/2:ℝ)) ≤ 2 * (4478/1000:ℝ)⁻¹ := by linarith [hexp]
    have h3 : (2:ℝ) * (4478/1000:ℝ)⁻¹ ≤ 447/1000 := by norm_num
    linarith
  rcases lt_or_ge (u^2) 3 with h | h
  · have hu3 : u ≤ Real.sqrt 3 := by
      have h1 : Real.sqrt (u^2) ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (le_of_lt h)
      rwa [Real.sqrt_sq hu] at h1
    exact le_trans (psi_increasing_sq hu3 hu (by rw [hsq3])) hval
  · exact le_trans (psi_decreasing_sq (u := Real.sqrt 3) (v := u) (by rw [hsq3]) (by rw [hsq3]; linarith)) hval

private lemma psi_le_quarter_exp {x : ℝ} (hx : 32 ≤ x^2) :
    (x^2 - 1) * Real.exp (-((x)^2)/2) ≤ Real.exp (-((x)^2)/4) := by
  have ht0 : (0:ℝ) ≤ x^2/4 := by positivity
  have hsum : (1:ℝ) + x^2/4 + (x^2/4)^2/2 + (x^2/4)^3/6 ≤ Real.exp (x^2/4) := by
    have h := Real.sum_le_exp_of_nonneg ht0 4
    simpa [Finset.sum_range_succ, Nat.factorial] using h
  have hpoly : x^2 - 1 ≤ 1 + x^2/4 + (x^2/4)^2/2 + (x^2/4)^3/6 := by
    nlinarith [hx, sq_nonneg (x^2 - 32), sq_nonneg (x^2)]
  have hexp1 : x^2 - 1 ≤ Real.exp (x^2/4) := le_trans hpoly hsum
  have hpos : (0:ℝ) ≤ Real.exp (-((x)^2)/2) := (Real.exp_pos _).le
  calc (x^2 - 1) * Real.exp (-((x)^2)/2)
      ≤ Real.exp (x^2/4) * Real.exp (-((x)^2)/2) := mul_le_mul_of_nonneg_right hexp1 hpos
    _ = Real.exp (-((x)^2)/4) := by
        rw [← Real.exp_add]
        congr 1
        ring

private lemma exp_neg_quarter_le_geom4 {u : ℝ} {n : ℕ}
    (hkey : (47/5) * ((n:ℕ) : ℝ) ≤ u^2/4) :
    Real.exp (-((u)^2)/4) ≤ (1/10000 : ℝ) ^ n := by
  have hbase : Real.exp (-(47/5) : ℝ) ≤ 1/10000 := by
    have hx0 : (0:ℝ) ≤ 47/5 := by norm_num
    have hS : (10000:ℝ) ≤ ∑ i ∈ Finset.range 16, ((47/5 : ℝ) ^ i / (i.factorial : ℝ)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h := exp_neg_le_inv_psum hx0 hS (by norm_num : (0:ℝ) < 10000)
    simpa using h
  calc Real.exp (-((u)^2)/4) ≤ Real.exp (-(47/5) * ((n:ℕ):ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = Real.exp (-(47/5) : ℝ) ^ n := by
        rw [show -(47/5) * ((n:ℕ):ℝ) = ((n:ℕ):ℝ) * (-(47/5)) by ring]
        exact Real.exp_nat_mul (-(47/5)) n
    _ ≤ (1/10000 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hbase n

private lemma geom_finset_le {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1/2) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n) : ∑ n ∈ S, q ^ n ≤ q / (1 - q) := by
  have hq1 : q ≠ 1 := by linarith
  have h1q : (0:ℝ) < 1 - q := by linarith
  set N : ℕ := S.sup id with hN
  have hsub : S ⊆ (Finset.range (N + 1)).erase 0 := by
    intro x hx
    have hx1 : 1 ≤ x := hS x hx
    have hxle : x ≤ N := by
      rw [hN]
      exact le_sup (s := S) (f := id) hx
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨by omega, Nat.lt_succ_of_le hxle⟩
  have hstep1 : ∑ n ∈ S, q ^ n ≤ ∑ n ∈ (Finset.range (N+1)).erase 0, q ^ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => pow_nonneg h0 x)
  have hzero : (0:ℕ) ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.succ_pos N)
  have herase : ∑ n ∈ (Finset.range (N+1)).erase 0, q ^ n
      = (∑ n ∈ Finset.range (N+1), q ^ n) - 1 := by
    have h := Finset.sum_erase_add (s := Finset.range (N+1)) (f := fun n => q^n) hzero
    simp only [pow_zero] at h
    linarith
  have hrange : ∑ n ∈ Finset.range (N+1), q ^ n ≤ 1/(1-q) := by
    have hg : ∑ n ∈ Finset.range (N+1), q ^ n = (q^(N+1) - 1)/(q-1) := geom_sum_eq hq1 (N+1)
    rw [hg]
    have key : (q^(N+1) - 1)/(q-1) * (1-q) = 1 - q^(N+1) := by
      field_simp
      ring
    have hmul : (q^(N+1) - 1)/(q-1) * (1-q) ≤ (1/(1-q)) * (1-q) := by
      rw [key, one_div, inv_mul_cancel₀ (ne_of_gt h1q)]
      have hp : (0:ℝ) ≤ q^(N+1) := pow_nonneg h0 (N+1)
      linarith
    exact le_of_mul_le_mul_right hmul h1q
  have hfin : 1/(1-q) - 1 = q/(1-q) := by
    field_simp
    ring
  linarith [hstep1, herase, hrange, hfin]

private lemma geom_int_le {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1/2) (S : Finset ℤ)
    (hS : ∀ j ∈ S, j ≠ 0 ∧ j ≠ -1) : ∑ j ∈ S, q ^ j.natAbs ≤ 2 * (q/(1-q)) := by
  set Sp : Finset ℤ := S.filter (fun j => 1 ≤ j) with hSp
  set Sn : Finset ℤ := S.filter (fun j => ¬(1 ≤ j)) with hSn
  have hsplit : ∑ j ∈ Sp, q ^ j.natAbs + ∑ j ∈ Sn, q ^ j.natAbs = ∑ j ∈ S, q ^ j.natAbs := by
    rw [hSp, hSn]
    exact Finset.sum_filter_add_sum_filter_not S (fun j : ℤ => 1 ≤ j) (fun j : ℤ => q ^ j.natAbs)
  have hSp' : ∀ j ∈ Sp, 1 ≤ j := by
    intro j hj
    rw [hSp] at hj
    exact (Finset.mem_filter.mp hj).2
  have hSn' : ∀ j ∈ Sn, j ≤ -2 := by
    intro j hj
    rw [hSn] at hj
    obtain ⟨hjS, hj1⟩ := Finset.mem_filter.mp hj
    obtain ⟨h0j, hm1⟩ := hS j hjS
    omega
  have hpos : ∑ j ∈ Sp, q ^ j.natAbs ≤ q/(1-q) := by
    have himg : ∑ j ∈ Sp, q ^ j.natAbs = ∑ n ∈ Sp.image (fun j : ℤ => j.natAbs), q ^ n := by
      rw [Finset.sum_image (s := Sp) (g := fun j : ℤ => j.natAbs) (f := fun n : ℕ => q ^ n)]
      intro x hx y hy hxy
      have hx1 : 1 ≤ x := hSp' x hx
      have hy1 : 1 ≤ y := hSp' y hy
      have hc : ((x.natAbs : ℤ)) = ((y.natAbs : ℤ)) := by exact_mod_cast hxy
      rw [Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_pos (by omega : (0:ℤ) < x), abs_of_pos (by omega : (0:ℤ) < y)] at hc
      exact hc
    rw [himg]
    exact geom_finset_le h0 hq _ (fun n hn => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      have hj1 : 1 ≤ j := hSp' j hj
      have hp := Int.natAbs_pos.mpr (by omega : j ≠ 0)
      omega)
  have hneg : ∑ j ∈ Sn, q ^ j.natAbs ≤ q/(1-q) := by
    have himg : ∑ j ∈ Sn, q ^ j.natAbs = ∑ n ∈ Sn.image (fun j : ℤ => j.natAbs), q ^ n := by
      rw [Finset.sum_image (s := Sn) (g := fun j : ℤ => j.natAbs) (f := fun n : ℕ => q ^ n)]
      intro x hx y hy hxy
      have hx1 : x ≤ -2 := hSn' x hx
      have hy1 : y ≤ -2 := hSn' y hy
      have hc : ((x.natAbs : ℤ)) = ((y.natAbs : ℤ)) := by exact_mod_cast hxy
      rw [Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_neg (by omega : x < 0), abs_of_neg (by omega : y < 0)] at hc
      omega
    rw [himg]
    exact geom_finset_le h0 hq _ (fun n hn => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      have hj1 : j ≤ -2 := hSn' j hj
      have hp := Int.natAbs_pos.mpr (by omega : j ≠ 0)
      omega)
  linarith [hsplit, hpos, hneg]

private lemma psiR_far (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℤ) (hj : 2 ≤ j ∨ j ≤ -3) :
    psiR (((j:ℝ) + a) * (27/5)) ≤ (1/10000 : ℝ) ^ j.natAbs := by
  have hcast : ((j.natAbs : ℕ) : ℝ) = |(j:ℝ)| := natAbs_cast_real j
  have habs : (2:ℝ) ≤ |(j:ℝ) + a| := by
    rcases hj with h | h
    · have hR : (2:ℝ) ≤ (j:ℝ) := by exact_mod_cast h
      have hpos : (0:ℝ) < (j:ℝ) + a := by linarith
      rw [abs_of_pos hpos]
      linarith
    · have hR : (j:ℝ) ≤ -3 := by exact_mod_cast h
      have hneg : (j:ℝ) + a < 0 := by linarith
      rw [abs_of_neg hneg]
      linarith
  have hu2 : (32:ℝ) ≤ (((j:ℝ) + a) * (27/5))^2 := by
    have h4 : (4:ℝ) ≤ ((j:ℝ) + a)^2 := by
      have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) habs 2
      nlinarith [h2, sq_abs ((j:ℝ) + a)]
    nlinarith [h4, sq_nonneg ((j:ℝ) + a)]
  have hkey : (47/5) * ((j.natAbs : ℕ) : ℝ) ≤ (((j:ℝ) + a) * (27/5))^2/4 := by
    rcases hj with h | h
    · have hR : (2:ℝ) ≤ (j:ℝ) := by exact_mod_cast h
      have hj0 : (0:ℝ) ≤ (j:ℝ) := by linarith
      have hpos : (j:ℝ) = ((j.natAbs : ℕ) : ℝ) := by
        have h1 : |(j:ℝ)| = (j:ℝ) := abs_of_nonneg hj0
        rw [← hcast] at h1
        linarith
      have hsq : (j:ℝ)^2 ≤ ((j:ℝ) + a)^2 := by
        nlinarith [mul_nonneg hj0 ha0, sq_nonneg a]
      nlinarith [hpos, hR, hsq]
    · have hR : (j:ℝ) ≤ -3 := by exact_mod_cast h
      have hneg : (j:ℝ) = -((j.natAbs : ℕ) : ℝ) := by
        have h1 : |(j:ℝ)| = -(j:ℝ) := abs_of_neg (by linarith)
        rw [← hcast] at h1
        linarith
      set n : ℝ := ((j.natAbs : ℕ) : ℝ) with hn
      have hjn : (j:ℝ) = -n := hneg
      have hn3 : (3:ℝ) ≤ n := by linarith
      have hg : (2*n/3) ≤ |(j:ℝ) + a| := by
        have hs : (j:ℝ) + a < 0 := by rw [hjn]; linarith
        rw [abs_of_neg hs, hjn]
        nlinarith
      have hg2 : (2*n/3)^2 ≤ ((j:ℝ) + a)^2 := by
        have h2 := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 2*n/3) hg 2
        nlinarith [h2, sq_abs ((j:ℝ) + a)]
      nlinarith [hg2, hn3]
  exact le_trans (psi_le_quarter_exp hu2) (exp_neg_quarter_le_geom4 hkey)

private lemma psiR_mid {a : ℝ} {j : ℤ} (h : 1 ≤ |(j:ℝ) + a|) :
    psiR (((j:ℝ) + a) * (27/5)) ≤ 22/1000000 := by
  have hu : (27/5:ℝ) ≤ |((j:ℝ) + a) * (27/5)| := by
    rw [abs_mul]
    have h2 : |((27:ℝ)/5)| = 27/5 := by norm_num
    rw [h2]
    nlinarith
  have hsq : ((27/5:ℝ))^2 ≤ (((j:ℝ) + a) * (27/5))^2 := by
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/5) hu 2
    nlinarith [h3, sq_abs (((j:ℝ) + a) * (27/5))]
  exact le_trans (psi_decreasing_sq (u := (27/5:ℝ)) (v := ((j:ℝ) + a) * (27/5)) (by norm_num) hsq) psi_27_5

private lemma pair_bound_half (a : ℝ) (ha0 : 0 ≤ a) (ha2 : a ≤ 1/2) :
    max (psiR (a * (27/5))) 0 + max (psiR ((1 - a) * (27/5))) 0 ≤ 4685/10000 := by
  have h2r : (1 - a) * (27/5) = 27/5 - a * (27/5) := by ring
  rcases lt_or_ge a (1/3) with h | h
  · have hu1nn : (0:ℝ) ≤ a * (27/5) := by nlinarith
    have hu2ge : (18/5:ℝ) ≤ (1 - a) * (27/5) := by rw [h2r]; nlinarith
    have hm1 : max (psiR (a * (27/5))) 0 ≤ 447/1000 := max_le (psi_peak _ hu1nn) (by norm_num)
    have hdec : psiR ((1 - a) * (27/5)) ≤ psiR ((18:ℝ)/5) :=
      psi_decreasing_sq (u := (18:ℝ)/5) (v := (1 - a) * (27/5)) (by norm_num) (by rw [h2r]; nlinarith)
    have hm2 : max (psiR ((1 - a) * (27/5))) 0 ≤ 184/10000 := max_le (le_trans hdec psi_18_5) (by norm_num)
    linarith
  · rcases lt_or_ge a (19/54) with h2 | h2
    · have hu2ge : (7/2:ℝ) ≤ (1 - a) * (27/5) := by rw [h2r]; nlinarith
      have hdec1 : psiR (a * (27/5)) ≤ psiR ((9:ℝ)/5) :=
        psi_decreasing_sq (u := (9:ℝ)/5) (v := a * (27/5)) (by norm_num) (by nlinarith)
      have hdec2 : psiR ((1 - a) * (27/5)) ≤ psiR ((7:ℝ)/2) :=
        psi_decreasing_sq (u := (7:ℝ)/2) (v := (1 - a) * (27/5)) (by norm_num) (by rw [h2r]; nlinarith)
      have hm1 : max (psiR (a * (27/5))) 0 ≤ 4436/10000 := max_le (le_trans hdec1 psi_9_5) (by norm_num)
      have hm2 : max (psiR ((1 - a) * (27/5))) 0 ≤ 247/10000 := max_le (le_trans hdec2 psi_7_2) (by norm_num)
      linarith
    · rcases lt_or_ge a (10/27) with h3 | h3
      · have hu2ge : (17/5:ℝ) ≤ (1 - a) * (27/5) := by rw [h2r]; nlinarith
        have hdec1 : psiR (a * (27/5)) ≤ psiR ((19:ℝ)/10) :=
          psi_decreasing_sq (u := (19:ℝ)/10) (v := a * (27/5)) (by norm_num) (by nlinarith)
        have hdec2 : psiR ((1 - a) * (27/5)) ≤ psiR ((17:ℝ)/5) :=
          psi_decreasing_sq (u := (17:ℝ)/5) (v := (1 - a) * (27/5)) (by norm_num) (by rw [h2r]; nlinarith)
        have hm1 : max (psiR (a * (27/5))) 0 ≤ 4293/10000 := max_le (le_trans hdec1 psi_19_10) (by norm_num)
        have hm2 : max (psiR ((1 - a) * (27/5))) 0 ≤ 327/10000 := max_le (le_trans hdec2 psi_17_5) (by norm_num)
        linarith
      · rcases lt_or_ge a (11/27) with h4 | h4
        · have hu2ge : (16/5:ℝ) ≤ (1 - a) * (27/5) := by rw [h2r]; nlinarith
          have hdec1 : psiR (a * (27/5)) ≤ psiR (2:ℝ) :=
            psi_decreasing_sq (u := (2:ℝ)) (v := a * (27/5)) (by norm_num) (by nlinarith)
          have hdec2 : psiR ((1 - a) * (27/5)) ≤ psiR ((16:ℝ)/5) :=
            psi_decreasing_sq (u := (16:ℝ)/5) (v := (1 - a) * (27/5)) (by norm_num) (by rw [h2r]; nlinarith)
          have hm1 : max (psiR (a * (27/5))) 0 ≤ 4066/10000 := max_le (le_trans hdec1 psi_2) (by norm_num)
          have hm2 : max (psiR ((1 - a) * (27/5))) 0 ≤ 554/10000 := max_le (le_trans hdec2 psi_16_5) (by norm_num)
          linarith
        · rcases lt_or_ge a (4/9) with h5 | h5
          · have hu2ge : (3:ℝ) ≤ (1 - a) * (27/5) := by rw [h2r]; nlinarith
            have hdec1 : psiR (a * (27/5)) ≤ psiR ((11:ℝ)/5) :=
              psi_decreasing_sq (u := (11:ℝ)/5) (v := a * (27/5)) (by norm_num) (by nlinarith)
            have hdec2 : psiR ((1 - a) * (27/5)) ≤ psiR (3:ℝ) :=
              psi_decreasing_sq (u := (3:ℝ)) (v := (1 - a) * (27/5)) (by norm_num) (by rw [h2r]; nlinarith)
            have hm1 : max (psiR (a * (27/5))) 0 ≤ 3417/10000 := max_le (le_trans hdec1 psi_11_5) (by norm_num)
            have hm2 : max (psiR ((1 - a) * (27/5))) 0 ≤ 889/10000 := max_le (le_trans hdec2 psi_3) (by norm_num)
            linarith
          · have hu2ge : (27/10:ℝ) ≤ (1 - a) * (27/5) := by rw [h2r]; nlinarith
            have hdec1 : psiR (a * (27/5)) ≤ psiR ((12:ℝ)/5) :=
              psi_decreasing_sq (u := (12:ℝ)/5) (v := a * (27/5)) (by norm_num) (by nlinarith)
            have hdec2 : psiR ((1 - a) * (27/5)) ≤ psiR ((27:ℝ)/10) :=
              psi_decreasing_sq (u := (27:ℝ)/10) (v := (1 - a) * (27/5)) (by norm_num) (by rw [h2r]; nlinarith)
            have hm1 : max (psiR (a * (27/5))) 0 ≤ 2673/10000 := max_le (le_trans hdec1 psi_12_5) (by norm_num)
            have hm2 : max (psiR ((1 - a) * (27/5))) 0 ≤ 1644/10000 := max_le (le_trans hdec2 psi_27_10) (by norm_num)
            linarith

private lemma pair_bound (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    max (psiR (a * (27/5))) 0 + max (psiR ((1 - a) * (27/5))) 0 ≤ 4685/10000 := by
  rcases lt_or_ge a (1/2) with h | h
  · exact pair_bound_half a ha0 (le_of_lt h)
  · have h1 : (0:ℝ) ≤ 1 - a := by linarith
    have h2 : (1 - a) ≤ 1/2 := by linarith
    have hb := pair_bound_half (1 - a) h1 h2
    have heq : (1:ℝ) - (1 - a) = a := by ring
    rw [heq] at hb
    rw [add_comm]
    exact hb

theorem psi_phase_tail_27_5 (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (J : Finset ℤ) :
    (Finset.sum J (fun j => max ((((((j : ℝ) + a) * (27/5))^2 - 1) * Real.exp (-(((((j : ℝ) + a) * (27/5))^2))/2))) 0)) ≤ 47/100 := by
  show (Finset.sum J (fun j => max (psiR (((j : ℝ) + a) * (27/5))) 0)) ≤ 47/100
  set A : Finset ℤ := J.filter (fun j => j = -1 ∨ j = 0) with hA
  set B : Finset ℤ := J.filter (fun j => ¬(j = -1 ∨ j = 0)) with hB
  set C : Finset ℤ := B.filter (fun j => j = 1 ∨ j = -2) with hC
  set D : Finset ℤ := B.filter (fun j => ¬(j = 1 ∨ j = -2)) with hD
  have hsplit1 : (∑ j ∈ A, max (psiR (((j : ℝ) + a) * (27/5))) 0)
      + (∑ j ∈ B, max (psiR (((j : ℝ) + a) * (27/5))) 0)
      = ∑ j ∈ J, max (psiR (((j : ℝ) + a) * (27/5))) 0 := by
    rw [hA, hB]
    exact Finset.sum_filter_add_sum_filter_not J (fun j : ℤ => j = -1 ∨ j = 0)
      (fun j : ℤ => max (psiR (((j : ℝ) + a) * (27/5))) 0)
  have hsplit2 : (∑ j ∈ C, max (psiR (((j : ℝ) + a) * (27/5))) 0)
      + (∑ j ∈ D, max (psiR (((j : ℝ) + a) * (27/5))) 0)
      = ∑ j ∈ B, max (psiR (((j : ℝ) + a) * (27/5))) 0 := by
    rw [hC, hD]
    exact Finset.sum_filter_add_sum_filter_not B (fun j : ℤ => j = 1 ∨ j = -2)
      (fun j : ℤ => max (psiR (((j : ℝ) + a) * (27/5))) 0)
  have hA_le : (∑ j ∈ A, max (psiR (((j : ℝ) + a) * (27/5))) 0) ≤ 4685/10000 := by
    have hsub : A ⊆ ({(-1:ℤ), 0} : Finset ℤ) := by
      intro j hj
      rw [hA] at hj
      obtain ⟨-, hp⟩ := Finset.mem_filter.mp hj
      rcases hp with hp | hp <;> simp [hp]
    have hstep : (∑ j ∈ A, max (psiR (((j : ℝ) + a) * (27/5))) 0)
        ≤ ∑ j ∈ ({(-1:ℤ), 0} : Finset ℤ), max (psiR (((j : ℝ) + a) * (27/5))) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => le_max_right _ _)
    have hval : (∑ j ∈ ({(-1:ℤ), 0} : Finset ℤ), max (psiR (((j : ℝ) + a) * (27/5))) 0)
        = max (psiR ((1 - a) * (27/5))) 0 + max (psiR (a * (27/5))) 0 := by
      rw [Finset.sum_insert (by norm_num), Finset.sum_singleton]
      have hm1 : psiR ((((-1:ℤ) : ℝ) + a) * (27/5)) = psiR ((1 - a) * (27/5)) := by
        have harg : ((((-1:ℤ) : ℝ) + a) * (27/5)) = -((1 - a) * (27/5)) := by
          push_cast
          ring
        rw [harg, psiR_neg]
      have h0 : psiR ((((0:ℤ) : ℝ) + a) * (27/5)) = psiR (a * (27/5)) := by
        norm_num
      rw [hm1, h0]
    calc (∑ j ∈ A, max (psiR (((j : ℝ) + a) * (27/5))) 0)
        ≤ ∑ j ∈ ({(-1:ℤ), 0} : Finset ℤ), max (psiR (((j : ℝ) + a) * (27/5))) 0 := hstep
      _ = max (psiR ((1 - a) * (27/5))) 0 + max (psiR (a * (27/5))) 0 := hval
      _ = max (psiR (a * (27/5))) 0 + max (psiR ((1 - a) * (27/5))) 0 := add_comm _ _
      _ ≤ 4685/10000 := pair_bound a ha0 ha1
  have hC_le : (∑ j ∈ C, max (psiR (((j : ℝ) + a) * (27/5))) 0) ≤ 2 * (22/1000000) := by
    have hCcard : C.card ≤ 2 := by
      have hsub : C ⊆ ({1, -2} : Finset ℤ) := by
        intro j hj
        rw [hC, hB] at hj
        obtain ⟨-, hp⟩ := Finset.mem_filter.mp hj
        rcases hp with hp | hp <;> simp [hp]
      have h2 := Finset.card_le_card hsub
      simpa using h2
    have h1 : (∑ j ∈ C, max (psiR (((j : ℝ) + a) * (27/5))) 0) ≤ C.card • (22/1000000) := by
      apply Finset.sum_le_card_nsmul
      intro j hj
      rw [hC, hB] at hj
      obtain ⟨-, hp⟩ := Finset.mem_filter.mp hj
      rcases hp with hp | hp
      · rw [hp]
        have habs : (1:ℝ) ≤ |(((1:ℤ)) : ℝ) + a| := by
          have h' : (((1:ℤ)) : ℝ) + a = 1 + a := by push_cast; ring
          rw [h', abs_of_pos (by linarith : (0:ℝ) < 1 + a)]
          linarith
        exact max_le (psiR_mid habs) (by norm_num)
      · rw [hp]
        have habs : (1:ℝ) ≤ |(((-2:ℤ)) : ℝ) + a| := by
          have h' : (((-2:ℤ)) : ℝ) + a = a - 2 := by push_cast; ring
          rw [h', abs_of_neg (by linarith : a - 2 < 0)]
          linarith
        exact max_le (psiR_mid habs) (by norm_num)
    have hc2 : (C.card : ℝ) ≤ 2 := by
      have h3 := hCcard
      exact_mod_cast h3
    have hpos : (0:ℝ) ≤ 22/1000000 := by norm_num
    calc (∑ j ∈ C, max (psiR (((j : ℝ) + a) * (27/5))) 0) ≤ C.card • (22/1000000) := h1
      _ = (C.card : ℝ) * (22/1000000) := by rw [nsmul_eq_mul]
      _ ≤ 2 * (22/1000000) := by nlinarith [hc2, hpos]
  have hD_le : (∑ j ∈ D, max (psiR (((j : ℝ) + a) * (27/5))) 0)
      ≤ 2 * ((1/10000:ℝ)/(1 - 1/10000)) := by
    have h1 : (∑ j ∈ D, max (psiR (((j : ℝ) + a) * (27/5))) 0)
        ≤ ∑ j ∈ D, (1/10000:ℝ) ^ j.natAbs := by
      apply Finset.sum_le_sum
      intro j hj
      rw [hD, hB] at hj
      obtain ⟨hjB, hj1⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjJ, hj0⟩ := Finset.mem_filter.mp hjB
      have e1 : j ≠ -1 := fun hh => hj0 (Or.inl hh)
      have e2 : j ≠ 0 := fun hh => hj0 (Or.inr hh)
      have e3 : j ≠ 1 := fun hh => hj1 (Or.inl hh)
      have e4 : j ≠ -2 := fun hh => hj1 (Or.inr hh)
      have hge : 2 ≤ j ∨ j ≤ -3 := by omega
      exact max_le (psiR_far a ha0 ha1 j hge) (by positivity)
    have h2 : (∑ j ∈ D, (1/10000:ℝ) ^ j.natAbs) ≤ 2 * ((1/10000:ℝ)/(1 - 1/10000)) := by
      apply geom_int_le (by norm_num : (0:ℝ) ≤ 1/10000) (by norm_num : (1/10000:ℝ) ≤ 1/2)
      intro j hj
      rw [hD, hB] at hj
      obtain ⟨hjB, -⟩ := Finset.mem_filter.mp hj
      obtain ⟨-, hp⟩ := Finset.mem_filter.mp hjB
      exact ⟨fun hh => hp (Or.inr hh), fun hh => hp (Or.inl hh)⟩
    linarith
  have htot : (4685/10000 : ℝ) + 2 * (22/1000000) + 2 * ((1/10000:ℝ)/(1 - 1/10000)) ≤ 47/100 := by
    norm_num
  linarith [hsplit1, hsplit2, hA_le, hC_le, hD_le, htot]
