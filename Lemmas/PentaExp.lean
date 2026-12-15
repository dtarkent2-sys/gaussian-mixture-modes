module

public import Lemmas.PentaCert

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

lemma exp_neg_upper {A : ℝ} {k : ℕ} {s T : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hA : (k : ℝ) + s ≤ A ^ 2 / 2)
    (hT : (3678794413 / 10000000000 : ℝ) ^ k *
      (∑ i ∈ Finset.range 10, s ^ i / (i.factorial : ℝ))⁻¹ ≤ T) :
    Real.exp (-(1 / 2 : ℝ) * A ^ 2) ≤ T := by
  have h1 : Real.exp (-(1 / 2 : ℝ) * A ^ 2) ≤ Real.exp (-((k : ℝ) + s)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  exact le_trans h1 (exp_neg_le_split k hs0 hs1 hT)

lemma exp_neg_lower {A : ℝ} {k : ℕ} {s T : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hA : A ^ 2 / 2 ≤ (k : ℝ) + s)
    (hT : T ≤ (3678794411 / 10000000000 : ℝ) ^ k *
      (∑ i ∈ Finset.range 10, s ^ i / (i.factorial : ℝ) +
        s ^ 10 * 11 / ((10 : ℕ).factorial * 10))⁻¹) :
    T ≤ Real.exp (-(1 / 2 : ℝ) * A ^ 2) := by
  have h1 : Real.exp (-((k : ℝ) + s)) ≤ Real.exp (-(1 / 2 : ℝ) * A ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  exact le_trans (exp_neg_ge_split k hs0 hs1 hT) h1

end GmmModes
