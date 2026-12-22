module

public import PottsFields.PottsLocalFields
public import PottsFields.EqualityComponents
public import PottsFields.EqualityBiclique

@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

open scoped Classical
variable {V : Type*} [Fintype V] {q : ℕ}

/-- The equality cases stated in Theorem 1.1 hold for every symmetric
entrywise nonnegative interaction, also in the presence of isolates. -/
theorem biclique_fields_equality (G : SimpleGraph V)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j)
    (p : V → Fin q → ℝ) (hp : ∀ v i, 0 ≤ p v i) (hg : BicliqueFields G p) :
    partFunLoc G W hW p = boundB G W hW p := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [partFunLoc_components, boundB_components]
  refine Finset.prod_congr rfl fun c _ => ?_
  rcases hg c with hi|⟨s,t,hs,ht,e,B,C,he,hB,hC⟩
  · exact edgeless_equality (G.induce c.supp) hi W hW _
  · exact (partFunLoc_biclique (G.induce c.supp) e he W hW _ B C hB hC).trans
      (boundB_biclique (G.induce c.supp) hs ht e he W hW hWn _
        (fun v => hp v.val) B C hB hC).symm

/-- The equality direction for the ordinary Potts model, stated more generally. -/
theorem union_equality {d : ℕ} (G : SimpleGraph V) (hd : 1 ≤ d)
    (hg : IsDisjointUnionOfKdd G d)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j) :
    partFunLoc G W hW (fun _ _ => 1) = boundB G W hW (fun _ _ => 1) := by
  refine biclique_fields_equality G W hW hWn _ (fun _ _ => zero_le_one) ?_
  intro c
  obtain ⟨e⟩ := hg c
  refine Or.inr ⟨d,d,hd,hd,e.symm.toEquiv,fun _ => 1,fun _ => 1, ?_, fun _ => rfl, fun _ => rfl⟩
  intro x y
  exact e.symm.map_adj_iff

end PottsFields.PottsLocalFields
