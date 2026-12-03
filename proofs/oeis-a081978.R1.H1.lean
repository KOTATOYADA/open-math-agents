import OMAReductions.R_oeis_a081978_R1

-- Credit: @KOTATOYADA. Witness indices are listed in the parent reduction.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 := by
  intro j hj hmax
  interval_cases j
  · exact ⟨3, by decide, by decide +kernel⟩
  · exact ⟨7, by decide, by decide +kernel⟩
  · exact ⟨11, by decide, by decide +kernel⟩
  · exact ⟨31, by decide, by decide +kernel⟩
  · exact ⟨23, by decide, by decide +kernel⟩
  · exact ⟨127, by decide, by decide +kernel⟩
  · exact ⟨15, by decide, by decide +kernel⟩
  · exact ⟨24, by decide, by decide +kernel⟩
  · exact ⟨32, by decide, by decide +kernel⟩
