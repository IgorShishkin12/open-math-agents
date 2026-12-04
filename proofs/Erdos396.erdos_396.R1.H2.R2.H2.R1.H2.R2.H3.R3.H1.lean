import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R3
import Mathlib

/-!
Step `Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R3.H1`.

A closed arithmetic side-condition of its reduction: proved directly from the
division-with-remainder identities for `p ^ j`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R3.H1 := by
  intro n p j hp
  have hd : 0 < p ^ j := pow_pos hp j
  first
    | (rw [Nat.le_div_iff_mul_le hd, ← Nat.mul_assoc]
       exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ j)))
    | (rw [Nat.le_div_iff_mul_le hd]
       nlinarith [Nat.div_mul_le_self n (p ^ j)])
    | (have h2 : (2 * (n / p ^ j) * p ^ j) / p ^ j = 2 * (n / p ^ j) := Nat.mul_div_cancel _ hd
       have h3 : 2 * (n / p ^ j) * p ^ j ≤ 2 * n := by nlinarith [Nat.div_mul_le_self n (p ^ j)]
       rw [← h2]
       exact Nat.div_le_div_right h3)
    | (rw [Nat.le_div_iff_mul_le hd, ← Nat.mul_assoc]
       exact mul_le_mul_left' (Nat.div_mul_le_self n (p ^ j)) 2)
