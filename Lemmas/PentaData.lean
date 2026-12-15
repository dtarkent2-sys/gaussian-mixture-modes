module

public import Lemmas.PentaExp

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open GmmModes

namespace GmmModes

lemma penta_offset_g (i : Fin 5) : (pentaS i).offset = 25 / 16 := by
  fin_cases i <;> rfl

lemma normProj_penta_g (i : Fin 5) (q : Pt2) :
    normProj (pentaS i) q = pentaA i * q.1 + pentaB i * q.2 - 25 / 16 := by
  simp only [normProj, penta_offset_g i]
  rw [penta_cos i, penta_sin i]

end GmmModes
