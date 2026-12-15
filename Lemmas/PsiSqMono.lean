module

public import Mathlib

@[expose] public section
set_option autoImplicit false

theorem g_deriv (x : ℝ) :
    HasDerivAt (fun s : ℝ => (s - 1) * Real.exp (-s / 2)) ((3 - x) / 2 * Real.exp (-x / 2)) x := by
  have h1 : HasDerivAt (fun s : ℝ => s - 1) 1 x := by
    simpa using (hasDerivAt_id x).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s / 2)) (Real.exp (-x / 2) * (-1 / 2)) x := by
    have h : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) x := by
      simpa using ((hasDerivAt_id x).neg).div_const 2
    simpa using h.exp
  have h := h1.mul h2
  convert h using 1
  ring

theorem g_mono {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 3) :
    (a - 1) * Real.exp (-a / 2) ≤ (b - 1) * Real.exp (-b / 2) := by
  have hmono : MonotoneOn (fun s : ℝ => (s - 1) * Real.exp (-s / 2)) (Set.Iic 3) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 3) ?_ ?_ ?_
    · fun_prop
    · intro x _
      exact (g_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Iic] at hx
      have hx3 : x < 3 := by simpa using hx
      rw [(g_deriv x).deriv]
      have h1 : 0 < (3 - x) / 2 := by linarith
      exact le_of_lt (mul_pos h1 (Real.exp_pos _))
  exact hmono (show a ∈ Set.Iic 3 from le_trans hab hb)
    (show b ∈ Set.Iic 3 from hb) hab

theorem g_anti {a b : ℝ} (h3 : 3 ≤ a) (hab : a ≤ b) :
    (b - 1) * Real.exp (-b / 2) ≤ (a - 1) * Real.exp (-a / 2) := by
  have hanti : AntitoneOn (fun s : ℝ => (s - 1) * Real.exp (-s / 2)) (Set.Ici 3) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 3) ?_ ?_ ?_
    · fun_prop
    · intro x _
      exact (g_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx3 : 3 < x := by simpa using hx
      rw [(g_deriv x).deriv]
      have he : 0 < Real.exp (-x / 2) := Real.exp_pos _
      exact le_of_lt (mul_neg_of_neg_of_pos (by linarith) he)
  exact hanti (show a ∈ Set.Ici 3 from h3)
    (show b ∈ Set.Ici 3 from le_trans h3 hab) hab

theorem psi_increasing_sq {u v : ℝ} (huv : u ≤ v) (h0 : 0 ≤ u) (hv : v ^ 2 ≤ 3) :
    (u ^ 2 - 1) * Real.exp (-(u ^ 2) / 2) ≤ (v ^ 2 - 1) * Real.exp (-(v ^ 2) / 2) := by
  have h2 : u ^ 2 ≤ v ^ 2 := by nlinarith
  exact g_mono h2 hv

theorem psi_decreasing_sq {u v : ℝ} (h3 : 3 ≤ u ^ 2) (huv : u ^ 2 ≤ v ^ 2) :
    (v ^ 2 - 1) * Real.exp (-(v ^ 2) / 2) ≤ (u ^ 2 - 1) * Real.exp (-(u ^ 2) / 2) := by
  exact g_anti h3 huv

theorem psi_nonneg_of_one_le {u : ℝ} (h : 1 ≤ |u|) :
    0 ≤ (u ^ 2 - 1) * Real.exp (-(u ^ 2) / 2) := by
  have hs := sq_abs u
  have h0 : (0:ℝ) ≤ |u| := abs_nonneg u
  have h2 : (1:ℝ) ≤ u ^ 2 := by nlinarith
  exact mul_nonneg (by linarith) (Real.exp_pos _).le

theorem psi_nonpos_of_abs_le_one {u : ℝ} (h : |u| ≤ 1) :
    (u ^ 2 - 1) * Real.exp (-(u ^ 2) / 2) ≤ 0 := by
  have hs := sq_abs u
  have h0 : (0:ℝ) ≤ |u| := abs_nonneg u
  have h2 : u ^ 2 ≤ 1 := by nlinarith
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
