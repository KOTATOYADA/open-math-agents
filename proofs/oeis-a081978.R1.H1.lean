import OMAReductions.R_oeis_a081978_R1

-- The witnesses are the triangular indices listed in the parent reduction.
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 := by
  intro j hj hmax
  refine ⟨([3, 7, 11, 31, 23, 127, 15, 24, 32] : List ℕ)[j - 2]!, ?_⟩
  interval_cases j <;> decide +kernel
