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

theorem slab_lifting_theorem
    (k m : ℕ) (hk : 0 < k) (S : Fin k → Slab2D)
    (hnonpar : ∀ i j : Fin k, i ≠ j → Real.sin ((S i).angle - (S j).angle) ≠ 0)
    (p : Fin m → Pt2) (r : Fin m → ℝ) (hr : ∀ j : Fin m, 0 < r j)
    (c : Fin m → ℝ)
    (hdisj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (r j₁ + r j₂) ^ 2 < distSq (p j₁) (p j₂))
    (hconc : ∀ j : Fin m, IsStronglyConcaveOn (slabDensity S) (closedDisk (p j) (r j)) (c j))
    (hbdy : ∀ j : Fin m, ∀ y : Pt2, distSq y (p j) = (r j) ^ 2 →
      slabDensity S y < slabDensity S (p j)) :
    ∃ M : EqualWeightGMM2D k, HasAtLeastModes (gmmDensity M) (m + k) := by
  sorry

theorem gmm_modes_2d_pentagram_20 :
    ∃ M : EqualWeightGMM2D 5, HasAtLeastModes (gmmDensity M) 20 := by
  sorry

theorem gmm_modes_2d_two_thirds :
    ∀ m : ℕ, 0 < m →
      ∃ M : EqualWeightGMM2D (3 * m),
        HasAtLeastModes (gmmDensity M) (Nat.choose (3 * m + 1) 2 + (3 * m ^ 2) / 2) := by
  sorry
