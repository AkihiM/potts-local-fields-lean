module

public import PottsFields.StabLoss

/-! # Uniform positive gap for both deletion patterns (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000


private lemma ratio_compact {K : Set ℝ} (hK : IsCompact K) (L R : ℝ → ℝ)
    (hL : Continuous L) (hR : Continuous R)
    (hn : ∀ x ∈ K, 0 ≤ L x) (hlt : ∀ x ∈ K, L x < R x) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x ∈ K, L x ≤ c * R x := by
  have hp : ∀ x ∈ K, 0 < R x := fun x hx => (hn x hx).trans_lt (hlt x hx)
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1/2, by norm_num, by norm_num, by simp [he]⟩
  have hcon : ContinuousOn (fun x => L x / R x) K :=
    hL.continuousOn.div hR.continuousOn fun x hx => (hp x hx).ne'
  obtain ⟨t,ht,hm⟩ := hK.exists_isMaxOn hne hcon
  refine ⟨max (1/2) (L t / R t), lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) ((div_lt_one (hp t ht)).mpr (hlt t ht)), fun x hx => ?_⟩
  exact (div_le_iff₀ (hp x hx)).mp (le_max_of_le_right (hm hx))

def share (d : ℕ) : ℝ := ((d : ℝ) * ((d - 1 : ℕ) : ℝ))⁻¹

structure Loss (q d : ℕ) (x c : ℝ) : Prop where
  pos : 0 < c
  lt : c < 1
  tri : lTri q d x ^ (share d + share d) ≤ c * rTri q d x ^ (share d + share d)
  path : ∀ i, lPath q d x i ^ share d ≤ c * rPath q d x i ^ share d

lemma row_nn {q : ℕ} {x : ℝ} (hx : 0 ≤ x) (i j : Fin q) : 0 ≤ row q x i j := by
  rw [row_eq]; exact wn q hx i j

lemma lPath_nn {q d : ℕ} {x : ℝ} (hx : 0 ≤ x) (i : Fin q) : 0 ≤ lPath q d x i :=
  Finset.sum_nonneg fun j _ => mul_nonneg zero_le_one (Real.rpow_nonneg
    (Zst_nonneg _ _ _ _ _ (wn q hx) (row_nn hx j) (row_nn hx i)) _)

lemma lTri_nn {q d : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lTri q d x :=
  Finset.sum_nonneg fun j _ => mul_nonneg zero_le_one (Real.rpow_nonneg
    (Zst_nonneg _ _ _ _ _ (wn q hx) (row_nn hx j) (row_nn hx j)) _)

lemma uniform_loss {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) {K : Set ℝ}
    (hK : IsCompact K) (hK' : K ⊆ Set.Ico 0 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x ∈ K, Loss q d x c := by
  have hr : 0 < d - 1 := by omega
  have hs : 0 < share d := by unfold share; positivity
  have hW : ∀ i j : Fin q, Continuous (fun x => W q x i j) := by
    intro i j; by_cases h : i = j <;> simp [W,h] <;> fun_prop
  have hrow : ∀ i j : Fin q, Continuous (fun x => row q x i j) := by
    intro i j; simp only [row_eq]; exact hW i j
  have hp : ∀ i : Fin q, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x ∈ K,
      lPath q d x i ^ share d ≤ c * rPath q d x i ^ share d := fun i =>
    ratio_compact hK (fun x => lPath q d x i ^ share d) (fun x => rPath q d x i ^ share d)
      (by unfold lPath Zst; fun_prop (disch := right; positivity))
      (by unfold rPath Zst; fun_prop (disch := right; positivity))
      (fun _ hx => Real.rpow_nonneg (lPath_nn (hK' hx).1 _) _)
      (fun _ hx => Real.rpow_lt_rpow (lPath_nn (hK' hx).1 _) (path_gap hq hd (hK' hx).1 (hK' hx).2 _) hs)
  choose C hC0 hC1 hC using hp
  have ht := ratio_compact hK (fun x => lTri q d x ^ (share d + share d))
      (fun x => rTri q d x ^ (share d + share d))
      (by unfold lTri Zst; fun_prop (disch := right; positivity))
      (by unfold rTri Zst; fun_prop (disch := right; positivity))
      (fun _ hx => Real.rpow_nonneg (lTri_nn (hK' hx).1) _)
      (fun _ hx => Real.rpow_lt_rpow (lTri_nn (hK' hx).1) (tri_gap hq hd (hK' hx).1 (hK' hx).2) (add_pos hs hs))
  obtain ⟨t,ht0,ht1,ht⟩ := ht
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ C ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h0 : 0 < max t (C j) := lt_max_of_lt_left ht0
  have h1 := max_lt ht1 (hC1 j)
  refine ⟨_, h0, h1, fun x hx => ⟨h0, h1, ?_, fun i => ?_⟩⟩
  · exact (ht x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg
      ((lTri_nn (hK' hx).1).trans (tri_gap hq hd (hK' hx).1 (hK' hx).2).le) _))
  · exact (hC i x hx).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (hm i (Finset.mem_univ _)))
      (Real.rpow_nonneg ((lPath_nn (hK' hx).1 i).trans (path_gap hq hd (hK' hx).1 (hK' hx).2 i).le) _))

end PottsFields.PottsLocalFields.Stability
