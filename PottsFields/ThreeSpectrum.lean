module

public import PottsFields.ThreeNecessary

@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

variable {q : ℕ}

/- Adapted from Q102 P2 DoubleCovers.Basic.quad_eq_sum_eigen. -/
private lemma quad_eigen_sum (W : Matrix (Fin q) (Fin q) ℝ) (hH : W.IsHermitian)
    (x : Fin q → ℝ) :
    dotProduct x (W.mulVec x) =
      ∑ i : Fin q, hH.eigenvalues i * ((hH.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp i) ^ 2 := by
  let ev := hH.eigenvalues
  let b := hH.eigenvectorBasis
  let c : Fin q → ℝ := fun i => (b.repr (WithLp.toLp 2 x)).ofLp i
  have hx : x = ∑ i : Fin q, c i • (b i).ofLp := by
    have h := (b.sum_repr' (WithLp.toLp 2 x)).symm
    have h2 := congrArg WithLp.ofLp h
    simp only [c, b.repr_apply_apply]
    simpa [WithLp.ofLp_sum] using h2
  have hWx : W.mulVec x = ∑ i : Fin q, (ev i * c i) • (b i).ofLp := by
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  conv_lhs => rw [hWx, hx]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · rw [smul_dotProduct, dotProduct_smul]
    have hon : dotProduct (b i).ofLp (b i).ofLp = 1 := by
      have hsq : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, sq] using hsq
    simp [hon, c, ev, sq]; ring
  · intro j _ hji
    rw [smul_dotProduct, dotProduct_smul]
    have horth : dotProduct (b i).ofLp (b j).ofLp = 0 := by
      have := b.orthonormal.2 (Ne.symm hji)
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using this
    simp [horth]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A restriction violating condition (i) carries two positive directions. -/
theorem pairCondition_of_spectrum (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (hWn : ∀ i j, 0 ≤ W i j)
    (hs : Fintype.card {i : Fin q //
      0 < (LoopGraph.isHermitian_of_isSymm hW).eigenvalues i} ≤ 1) :
    PairCondition W := by
  classical
  intro i j _
  by_contra! hdet
  let hH := LoopGraph.isHermitian_of_isSymm hW
  have hi : 0 < W i i := by
    by_contra! hi
    exact hdet.not_ge ((mul_nonpos_of_nonpos_of_nonneg hi (hWn j j)).trans (sq_nonneg _))
  have hpos : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      0 < dotProduct (Pi.single i a + Pi.single j b)
        (W.mulVec (Pi.single i a + Pi.single j b)) := by
    intro a b hab
    simp only [Matrix.mulVec_add, add_dotProduct, single_dotProduct, Pi.add_apply,
      Matrix.mulVec, dotProduct_single, hW.apply i j]
    apply pos_of_mul_pos_right _ hi.le
    have hsq : 0 < (W i i * a + W i j * b) ^ 2 + (W i i * W j j - W i j ^ 2) * b ^ 2 := by
      by_cases hb : b = 0
      · have ha := hab.resolve_right (not_not.mpr hb)
        rw [hb, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
        positivity
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hdet)
          (sq_pos_of_ne_zero hb))
    linarith only [hsq]
  obtain ⟨k,hk⟩ : ∃ k, ∀ l, 0 < hH.eigenvalues l → k = l := by
    by_cases hex : ∃ k, 0 < hH.eigenvalues k
    · obtain ⟨k,hk⟩ := hex
      exact ⟨k, fun l hl => congrArg Subtype.val
        (Fintype.card_le_one_iff.mp hs ⟨k,hk⟩ ⟨l,hl⟩)⟩
    · exact ⟨i, fun l hl => (hex ⟨l,hl⟩).elim⟩
  let coeff := fun x : Fin q → ℝ =>
    (hH.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp k
  let x : Fin q → ℝ := Pi.single i 1
  let y : Fin q → ℝ := Pi.single j 1
  obtain ⟨a,b,hab,hz⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * coeff x + b * coeff y = 0 := by
    by_cases ha : coeff x = 0
    · exact ⟨1,0, Or.inl one_ne_zero, by rw [ha]; ring⟩
    · exact ⟨coeff y, -coeff x, Or.inr (neg_ne_zero.mpr ha), by ring⟩
  have hquad := hpos a b hab
  rw [quad_eigen_sum W hH] at hquad
  refine hquad.not_ge (Finset.sum_nonpos fun l _ => ?_)
  by_cases hl : 0 < hH.eigenvalues l
  · obtain rfl := hk _ hl
    have hz' : coeff (Pi.single i a + Pi.single j b) = 0 := by
      have hlin : coeff (a • x + b • y) = a * coeff x + b * coeff y := by
        simp [coeff, WithLp.toLp_add, WithLp.toLp_smul]
      rw [hz] at hlin
      simpa [x, y, ← Pi.single_smul] using hlin
    rw [show (hH.eigenvectorBasis.repr _).ofLp k = 0 from hz']
    norm_num
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hl) (sq_nonneg _)

end PottsFields.PottsLocalFields
