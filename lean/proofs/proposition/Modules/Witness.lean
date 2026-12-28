import Target
namespace ExactExample

noncomputable def channel : Fin 5 → Fin 3 → ℝ :=
  ![![1/2,0,0], ![1/8,1/2,0], ![1/8,0,1/2], ![7/120,13/30,13/30], ![23/120,1/15,1/15]]

noncomputable def law : Fin 3 → Fin 3 → ℝ :=
  ![![32/75,3/25,3/25], ![3/25,1/50,2/75], ![3/25,2/75,1/50]]

lemma witness : routSameMapRealizes 1 (1/5) := by
  refine ⟨channel,law,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro a i
    fin_cases a <;> fin_cases i <;> norm_num [channel]
  · intro i
    fin_cases i <;> norm_num [channel,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [law]
  · norm_num [law,Fin.sum_univ_succ]
  · intro a b
    fin_cases a <;> fin_cases b <;>
      norm_num [routSameMapProbability,channel,law,routTable7,routTable7Numerator,
        Fin.sum_univ_succ]
end ExactExample
