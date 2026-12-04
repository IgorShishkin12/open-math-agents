import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1
import Mathlib

/-!
Step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R2.H1.R1.H1`.

A closed arithmetic side-condition of its reduction, discharged from the
division-with-remainder identities.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1.H1 := by
  intro a h
  rcases h with ⟨j, hj, he⟩
  first
    | (have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
       rcases hcases with rfl | rfl | rfl <;> norm_num at he <;> omega)
    | (interval_cases j
       all_goals norm_num at he
       all_goals omega)
