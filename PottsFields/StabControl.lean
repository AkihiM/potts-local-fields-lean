module

public import PottsFields.StabDefs

/-! # Boundary controls (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000


open scoped Classical

private lemma bad_three : bad (⊤ : SimpleGraph (Fin 3)) 2 = 3 := by
  let T := (⊤ : SimpleGraph (Fin 3))
  have h : ∀ v, ¬ IsKddComponent T 2 (T.connectedComponentMk v) := by
    rintro v ⟨e⟩
    let C := T.connectedComponentMk v
    have hc : Fintype.card C.supp = Fintype.card (Fin 2 ⊕ Fin 2) := Fintype.card_congr e.toEquiv
    have hle : Fintype.card C.supp ≤ Fintype.card (Fin 3) :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    rw [hc] at hle
    norm_num at hle
  unfold bad
  change (Finset.univ.filter fun v => ¬ IsKddComponent T 2 (T.connectedComponentMk v)).card = 3
  simp [h]

/-- At x = 1 every assignment has unit weight. The entire triangle is
exceptional, so every strictly positive proposed rate fails. -/
theorem triangle_control :
    (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
    bad (⊤ : SimpleGraph (Fin 3)) 2 = 3 ∧
    ∀ η : ℝ, 0 < η →
      Zst (W 2 1) 2 2 (fun _ => 1) (fun _ => 1) ^ ((Fintype.card (Fin 3) : ℝ) / (2*2)) *
        Real.exp (-η * bad (⊤ : SimpleGraph (Fin 3)) 2) <
      partFun (⊤ : SimpleGraph (Fin 3)) (W 2 1) (symm 2 1) := by
  refine ⟨by simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 3)), bad_three, ?_⟩
  intro η hη
  have hZ : partFun (⊤ : SimpleGraph (Fin 3)) (W 2 1) (symm 2 1) = 8 := by
    have h : ∀ (σ : Fin 3 → Fin 2) (e : Sym2 (Fin 3)),
        edgeWeight (W 2 1) (symm 2 1) σ e = 1 := by
      intro σ e
      induction e using Sym2.ind with
      | _ a b => simp [edgeWeight_mk, W]
    norm_num [partFun, partFunP, h, Fintype.card_fun]
  have hB : Zst (W 2 1) 2 2 (fun _ => 1) (fun _ => 1) = 2 ^ (4 : ℕ) := by
    norm_num [Zst, W, Fintype.card_fun]
  rw [hZ, hB, bad_three, Fintype.card_fin, ← Real.rpow_natCast (2 : ℝ) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow : (2 : ℝ) ^ ((4 : ℕ) * (((3 : ℕ) : ℝ) / (2 * 2))) = 8 := by
    rw [show ((4 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) / (2 * 2)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hpow]
  exact mul_lt_of_lt_one_right (by norm_num) (Real.exp_lt_one_iff.mpr (by push_cast; linarith))

/-- Even excluding the endpoint, no uniform positive stability rate
works throughout the half-open interval. -/
theorem no_uniform_on_Ico (η : ℝ) (hη : 0 < η) :
    ∃ x ∈ Set.Ico (0 : ℝ) 1,
      Zst (W 2 x) 2 2 (fun _ => 1) (fun _ => 1) ^ ((Fintype.card (Fin 3) : ℝ) / (2*2)) *
        Real.exp (-η * bad (⊤ : SimpleGraph (Fin 3)) 2) <
      partFun (⊤ : SimpleGraph (Fin 3)) (W 2 x) (symm 2 x) := by
  let L : ℝ → ℝ := fun x => Zst (W 2 x) 2 2 (fun _ => 1) (fun _ => 1) ^
    ((Fintype.card (Fin 3) : ℝ) / (2*2)) * Real.exp (-η * bad (⊤ : SimpleGraph (Fin 3)) 2)
  let R : ℝ → ℝ := fun x => partFun (⊤ : SimpleGraph (Fin 3)) (W 2 x) (symm 2 x)
  have hW : ∀ i j, Continuous (fun x => W 2 x i j) := by
    intro i j; by_cases h : i = j <;> simp [W,h] <;> fun_prop
  have hE : ∀ (σ : Fin 3 → Fin 2) (e : Sym2 (Fin 3)),
      Continuous (fun x => edgeWeight (W 2 x) (symm 2 x) σ e) := by
    intro σ e
    induction e using Sym2.ind with
    | _ a b => exact hW _ _
  have hL : Continuous L := by unfold L Zst; fun_prop (disch := right; positivity)
  have hR : Continuous R := by unfold R partFun partFunP; fun_prop
  by_contra! h
  have hs : Set.Ico (0 : ℝ) 1 ⊆ {x | R x ≤ L x} := fun x hx => h x hx
  have h1 : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_lt_one.ne]; exact ⟨zero_le_one, le_rfl⟩
  exact (triangle_control.2.2 η hη).not_ge (closure_minimal hs (isClosed_le hR hL) h1)

end PottsFields.PottsLocalFields.Stability
