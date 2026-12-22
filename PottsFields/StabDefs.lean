module

public import PottsFields.PottsLocalFields

/-! # Ordinary Potts interaction and exceptional vertices (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000


lemma wn (q : ℕ) {x : ℝ} (hx : 0 ≤ x) : ∀ i j, 0 ≤ W q x i j := by
  intro i j
  unfold W; split <;> positivity

lemma off {q : ℕ} {x : ℝ} (i j : Fin q) (h : i ≠ j) : W q x i j = 1 := ite_eq_right h

lemma diag {q : ℕ} {x : ℝ} (i : Fin q) : W q x i i = x := ite_eq_left rfl

lemma zst_pos_of {q s t : ℕ} {B C : Fin q → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i)
    {i j : Fin q} (hne : i ≠ j) (hi : 0 < B i) (hj : 0 < C j) :
    0 < Zst (W q x) s t B C := by
  refine Finset.sum_pos' (fun σ _ =>
    mul_nonneg (Finset.prod_nonneg fun a _ => hB (σ a)) (pow_nonneg
      (Finset.sum_nonneg fun k _ => mul_nonneg (hC k)
        (Finset.prod_nonneg fun a _ => wn q hx (σ a) k)) _))
    ⟨fun _ => i, Finset.mem_univ _, mul_pos (Finset.prod_pos fun _ _ => hi) (pow_pos ?_ _)⟩
  refine Finset.sum_pos' (fun k _ => mul_nonneg (hC k)
      (Finset.prod_nonneg fun _ _ => wn q hx i k))
    ⟨j, Finset.mem_univ _, mul_pos hj (Finset.prod_pos fun _ _ => ?_)⟩
  rw [off i j hne]; exact one_pos

lemma zpos {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 ≤ x) (s t : ℕ) :
    0 < Zst (W q x) s t (fun _ => 1) (fun _ => 1) := by
  exact zst_pos_of hx (fun _ => zero_le_one) (fun _ => zero_le_one)
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp) one_pos one_pos

end PottsFields.PottsLocalFields.Stability
