module

public import Lemmas.GmmSlabFoundation
public import Lemmas.Pentagram
public import Lemmas.DoubleTriangleAssembly

@[expose] public section

set_option autoImplicit false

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
  exact GmmModes.slab_lifting_theorem_proved k m hk S hnonpar p r hr c hdisj hconc hbdy

theorem gmm_modes_2d_pentagram_20 :
    ∃ M : EqualWeightGMM2D 5, HasAtLeastModes (gmmDensity M) 20 := by
  obtain ⟨hr, hdisj, hconc, hbdy⟩ := penta_slab_data
  have h := slab_lifting_theorem 5 15 (by norm_num) pentaS penta_nonpar pentaP
    (fun _ : Fin 15 => (1 / 200 : ℝ)) hr (fun _ : Fin 15 => (1 / 250 : ℝ))
    hdisj hconc hbdy
  simpa using h

theorem gmm_modes_2d_two_thirds :
    ∀ m : ℕ, 0 < m →
      ∃ M : EqualWeightGMM2D (3 * m),
        HasAtLeastModes (gmmDensity M) (Nat.choose (3 * m + 1) 2 + (3 * m ^ 2) / 2) := by
  exact GmmModes.gmm_modes_2d_two_thirds_proved
