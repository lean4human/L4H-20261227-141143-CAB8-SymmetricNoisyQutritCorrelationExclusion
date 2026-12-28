import Target
import Witness
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact h 1 (1/5) (by norm_num) le_rfl (by norm_num) (by norm_num) ExactExample.witness
