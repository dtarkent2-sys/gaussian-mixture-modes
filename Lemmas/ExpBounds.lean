module

public import Mathlib

@[expose] public section

open Finset

theorem exp_neg_le_inv_partial_sum {x S : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hS : S ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) (hSpos : 0 < S) :
    Real.exp (-x) ≤ S⁻¹ := by
  have hexp : S ≤ Real.exp x := le_trans hS (Real.sum_le_exp_of_nonneg hx n)
  rw [Real.exp_neg]
  exact inv_anti₀ hSpos hexp

theorem exp_neg_nine_halves_le : Real.exp (-(9 / 2 : ℝ)) ≤ 1 / 80 := by
  have hS : (80 : ℝ) ≤ ∑ i ∈ Finset.range 8, ((9 / 2 : ℝ) ^ i / (i.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h := exp_neg_le_inv_partial_sum (x := (9 / 2 : ℝ)) (S := (80 : ℝ)) (n := 8)
    (by norm_num) hS (by norm_num)
  simpa using h
