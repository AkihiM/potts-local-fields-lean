module
public import PottsFields.PottsLocalFields
@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields

/-- Triangle-free case, with no restrictions on the diagonal or the spin count. -/
theorem triangle_free_bound {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V)
    (ht : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → False)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j)
    (lam : V → Fin q → ℝ) (hl : ∀ v i, 0 ≤ lam v i) :
    partFunLoc G W hW lam ≤ boundB G W hW lam :=
  field_bound_induction W hW hWn _ G rfl (.inl ht) lam hl

end PottsFields.PottsLocalFields
