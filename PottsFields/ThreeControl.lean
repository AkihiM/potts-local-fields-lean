module

public import PottsFields.ThreeNecessary

@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

/-- The pairwise condition cannot be dropped. For the identity interaction
and unit activities, every connected graph has exactly two monochromatic
colourings. On the triangle the right side of the bound is only 2^(3/4). -/
theorem identity_triangle_violation :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hW : W.IsSymm := Matrix.isSymm_one
    boundB (completeGraph 3) W hW (fun _ _ => 1) <
      partFunLoc (completeGraph 3) W hW (fun _ _ => 1) := by
  classical
  intro W hW
  have hn : ∀ i j, 0 ≤ W i j := by
    intro i j
    simp only [W, Matrix.one_apply]
    split_ifs <;> norm_num
  rw [boundB_regular (completeGraph 3) (by decide) (isRegularOfDegree_completeGraph 2)
    W hW hn (fun _ => 1) (fun _ => zero_le_one), Fintype.card_fin, weighted_tri, weighted_square]
  norm_num [W, Matrix.one_apply, Fin.sum_univ_two]
  exact Real.rpow_lt_self_of_one_lt (by norm_num) (by norm_num)

end PottsFields.PottsLocalFields
