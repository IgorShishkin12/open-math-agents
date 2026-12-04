import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
Step `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H2.R1.H1`.

A closed arithmetic side-condition of its reduction: proved directly from the
division-with-remainder identities for `p ^ j`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro n p i hmod
  by_cases hp : p = 0
  · subst hp
    rw [Nat.mod_zero] at hmod
    subst hmod
    simp [Nat.div_zero]
  · have hpos : 0 < p := Nat.pos_of_ne_zero hp
    have hsum : i + p * (n / p) = n := by rw [← hmod]; exact Nat.mod_add_div n p
    have hsub : n - i = p * (n / p) := by omega
    first
      | (rw [hsub]; exact Nat.mul_div_cancel_left _ hpos)
      | (rw [hsub, Nat.mul_div_cancel_left _ hpos])
      | (rw [hsub]; exact Nat.mul_div_cancel _ hpos)
