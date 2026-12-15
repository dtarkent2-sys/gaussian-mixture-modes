module

public import Mathlib

@[expose] public section

theorem quad_le_neg_of_disc {a11 a12 a22 c : ℝ}
    (h1 : a11 + c < 0) (h2 : 0 ≤ (a11 + c) * (a22 + c) - a12 ^ 2) :
    ∀ u v : ℝ, a11 * u ^ 2 + 2 * a12 * u * v + a22 * v ^ 2 ≤ -c * (u ^ 2 + v ^ 2) := by
  intro u v
  have key : (a11 + c) * ((a11 + c) * u ^ 2 + 2 * a12 * u * v + (a22 + c) * v ^ 2) =
      ((a11 + c) * u + a12 * v) ^ 2 + ((a11 + c) * (a22 + c) - a12 ^ 2) * v ^ 2 := by ring
  have hprod : 0 ≤ (a11 + c) * ((a11 + c) * u ^ 2 + 2 * a12 * u * v + (a22 + c) * v ^ 2) := by
    rw [key]
    have h1' : 0 ≤ ((a11 + c) * u + a12 * v) ^ 2 := sq_nonneg _
    have h2' : 0 ≤ ((a11 + c) * (a22 + c) - a12 ^ 2) * v ^ 2 := by
      have hv : 0 ≤ v ^ 2 := sq_nonneg v
      exact mul_nonneg h2 hv
    linarith
  have hQ : (a11 + c) * u ^ 2 + 2 * a12 * u * v + (a22 + c) * v ^ 2 ≤ 0 := by
    nlinarith [hprod, h1]
  linarith
