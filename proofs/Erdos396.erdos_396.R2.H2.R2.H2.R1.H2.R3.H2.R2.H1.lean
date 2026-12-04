import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
Step `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R3.H2.R2.H1`.

A closed arithmetic side-condition of its reduction: proved directly from the
division-with-remainder identities for `p ^ j`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R2.H1 := by
  intro n p j hp
  have hd : 0 < p ^ j := pow_pos hp j
  have hr : n % p ^ j < p ^ j := Nat.mod_lt n hd
  have hsum : n % p ^ j + p ^ j * (n / p ^ j) = n := Nat.mod_add_div n (p ^ j)
  first
    | (have hlt : 2 * n < (2 * (n / p ^ j) + 2) * p ^ j := by nlinarith
       have hdiv : (2 * n) / p ^ j < 2 * (n / p ^ j) + 2 := (Nat.div_lt_iff_lt_mul hd).mpr hlt
       omega)
    | (have hkey : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by nlinarith
       have h1 : (2 * (n % p ^ j)) / p ^ j ≤ 1 := by
         rw [Nat.div_le_iff_le_mul_add_pred hd]
         nlinarith
       have h2 : (2 * n) / p ^ j = (2 * (n % p ^ j)) / p ^ j + 2 * (n / p ^ j) := by
         rw [hkey, Nat.add_mul_div_left]
       omega)
    | (have hdiv : (2 * n) / p ^ j < 2 * (n / p ^ j) + 2 := by
         rw [Nat.div_lt_iff_lt_mul hd]
         nlinarith
       omega)
