import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1`.

A closed arithmetic side-condition of its reduction: proved directly from the
division-with-remainder identities for `p ^ j`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p i hmod hyp
  first
    | (refine ⟨0, ?_⟩
       rw [Nat.pow_zero, Nat.div_one, hmod]
       exact hyp)
    | (refine ⟨0, ?_⟩
       simp only [Nat.pow_zero, Nat.div_one, hmod]
       exact hyp)
    | exact ⟨0, by simpa [Nat.pow_zero, Nat.div_one] using hyp⟩
