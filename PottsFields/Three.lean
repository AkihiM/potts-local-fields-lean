module

public import PottsFields.ThreeSufficient
public import PottsFields.ThreeSpectrum

@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

/-- Theorem 5.1, all three equivalent conditions, including zero entries. -/
theorem three_equiv {q : ℕ} (hq : q ≤ 3) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j) :
    (PairCondition W ↔ AllFields W hW) ∧ (AllFields W hW ↔ CommonTriangle W hW) := by
  have h₁ : PairCondition W → AllFields W hW := by
    intro hc V _ G p hp
    exact bound_of_pairCondition G hq W hW hWn hc p hp
  have h₂ : AllFields W hW → CommonTriangle W hW := by
    intro h p hp
    exact h (completeGraph 3) (fun _ => p) (fun _ => hp)
  have h₃ := pairCondition_of_triangle W hW hWn
  exact ⟨⟨h₁, fun h => h₃ (h₂ h)⟩, ⟨h₂, fun h => h₁ (h₃ h)⟩⟩

/-- The spectral consequence in Theorem 5.1. -/
theorem bound_of_spectrum {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V)
    (hq : q ≤ 3) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j)
    (hs : Fintype.card {i : Fin q //
      0 < (LoopGraph.isHermitian_of_isSymm hW).eigenvalues i} ≤ 1)
    (p : V → Fin q → ℝ) (hp : ∀ v i, 0 ≤ p v i) :
    partFunLoc G W hW p ≤ boundB G W hW p :=
  bound_of_pairCondition G hq W hW hWn (pairCondition_of_spectrum W hW hWn hs) p hp

end PottsFields.PottsLocalFields
