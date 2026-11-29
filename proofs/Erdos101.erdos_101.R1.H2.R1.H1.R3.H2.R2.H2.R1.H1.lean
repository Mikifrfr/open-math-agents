import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R2.H2.R1.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R1.H1 := by
  intro S _ A hA L hL
  obtain ⟨-, h⟩ := hA L hL
  rw [← h, ← Set.ncard_coe_finset]
  congr
  ext p
  simp [and_comm]

