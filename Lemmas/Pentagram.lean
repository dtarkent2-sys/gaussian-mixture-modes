module

public import Lemmas.PentaD0
public import Lemmas.PentaD1
public import Lemmas.PentaD2
public import Lemmas.PentaD3
public import Lemmas.PentaD4
public import Lemmas.PentaD5
public import Lemmas.PentaD6
public import Lemmas.PentaD7
public import Lemmas.PentaD8
public import Lemmas.PentaD9
public import Lemmas.PentaD10
public import Lemmas.PentaD11
public import Lemmas.PentaD12
public import Lemmas.PentaD13
public import Lemmas.PentaD14

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open GmmModes

theorem penta_nonpar : ∀ i j : Fin 5, i ≠ j →
    Real.sin ((pentaS i).angle - (pentaS j).angle) ≠ 0 := by
  intro i j hij
  have h : Real.sin ((pentaS i).angle - (pentaS j).angle)
      = pentaB i * pentaA j - pentaA i * pentaB j := by
    rw [Real.sin_sub]
    simp only [penta_cos, penta_sin]
  rw [h]
  fin_cases i <;> fin_cases j <;>
    first
      | (exfalso; exact hij rfl)
      | (simp only [pentaA, pentaB]; norm_num)

theorem penta_slab_data :
      (∀ j : Fin 15, (0 : ℝ) < 1 / 200) ∧
      (∀ a b : Fin 15, a ≠ b →
        ((1 / 200 : ℝ) + 1 / 200) ^ 2 < distSq (pentaP a) (pentaP b)) ∧
      (∀ j : Fin 15, IsStronglyConcaveOn (slabDensity pentaS)
        (closedDisk (pentaP j) (1 / 200)) (1 / 250)) ∧
      (∀ j : Fin 15, ∀ y : Pt2, distSq y (pentaP j) = (1 / 200) ^ 2 →
        slabDensity pentaS y < slabDensity pentaS (pentaP j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; norm_num
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
        | (exfalso; exact hab rfl)
        | (simp only [pentaP, distSq]; norm_num)
  · intro j
    fin_cases j
    · exact d0.1
    · exact d1.1
    · exact d2.1
    · exact d3.1
    · exact d4.1
    · exact d5.1
    · exact d6.1
    · exact d7.1
    · exact d8.1
    · exact d9.1
    · exact d10.1
    · exact d11.1
    · exact d12.1
    · exact d13.1
    · exact d14.1
  · intro j
    fin_cases j
    · exact d0.2
    · exact d1.2
    · exact d2.2
    · exact d3.2
    · exact d4.2
    · exact d5.2
    · exact d6.2
    · exact d7.2
    · exact d8.2
    · exact d9.2
    · exact d10.2
    · exact d11.2
    · exact d12.2
    · exact d13.2
    · exact d14.2

theorem pentagram_slab_certificate :
    ∃ (S : Fin 5 → Slab2D) (p : Fin 15 → Pt2) (r : Fin 15 → ℝ) (c : Fin 15 → ℝ),
      (∀ j, 0 < r j) ∧
      (∀ a b : Fin 15, a ≠ b → (r a + r b) ^ 2 < distSq (p a) (p b)) ∧
      (∀ j, IsStronglyConcaveOn (slabDensity S) (closedDisk (p j) (r j)) (c j)) ∧
      (∀ j, ∀ y : Pt2, distSq y (p j) = (r j) ^ 2 →
        slabDensity S y < slabDensity S (p j)) :=
  ⟨pentaS, pentaP, (fun _ => 1 / 200), (fun _ => 1 / 250), penta_slab_data⟩
