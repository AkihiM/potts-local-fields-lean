module

public import PottsFields.PottsLocalFields

@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

open scoped Classical
variable {V : Type*} [Fintype V] {q : ℕ}

/-! Both quantities factor over connected components. -/

private lemma componentVertices (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (f : V → ℝ) :
    (∏ v, f v) = ∏ c : G.ConnectedComponent, ∏ v : c.supp, f v.val := by
  let e : (Σ c : G.ConnectedComponent, c.supp) ≃ V := G.verticesEquivSigmaConnectedComponent.symm
  rw [← Equiv.prod_comp e f, Fintype.prod_sigma]
  rfl

private lemma componentEdges (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (f : Sym2 V → ℝ) :
    (∏ e ∈ G.edgeFinset, f e) =
    ∏ c : G.ConnectedComponent, ∏ e ∈ (G.induce c.supp).edgeFinset, f (e.map Subtype.val) := by
  let e : (Σ c : G.ConnectedComponent, (G.induce c.supp).edgeSet) ≃ G.edgeSet :=
    G.edgeSetEquivSigmaConnectedComponent.symm
  rw [Finset.prod_subtype (p := fun t => t ∈ G.edgeSet) _ (fun _ => SimpleGraph.mem_edgeFinset)]
  rw [← Equiv.prod_comp e, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Finset.prod_subtype (p := fun t => t ∈ (G.induce c.supp).edgeSet) _
    (fun _ => SimpleGraph.mem_edgeFinset)]
  rfl

lemma partFunLoc_components (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (p : V → Fin q → ℝ) :
    partFunLoc G W hW p = ∏ c : G.ConnectedComponent,
      partFunLoc (G.induce c.supp) W hW (fun v => p v.val) := by
  classical
  let e : (V → Fin q) ≃ (∀ c : G.ConnectedComponent, c.supp → Fin q) :=
    (Equiv.arrowCongr G.verticesEquivSigmaConnectedComponent (Equiv.refl _)).trans
      (Equiv.piCurry (fun _ _ => Fin q))
  unfold partFunLoc
  let f := fun (c : G.ConnectedComponent) (σ : c.supp → Fin q) =>
    (∏ v, p v.val (σ v)) * ∏ t ∈ (G.induce c.supp).edgeFinset, edgeWeight W hW σ t
  trans ∏ c, ∑ σ, f c σ
  swap
  · refine Finset.prod_congr rfl fun c _ => Finset.sum_congr (by ext; simp) fun σ _ => ?_
    refine congrArg₂ (· * ·) rfl ?_
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  rw [Fintype.prod_sum f]
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  unfold f
  rw [componentVertices G (fun v => p v (σ v)), componentEdges G (edgeWeight W hW σ),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => congrArg₂ (· * ·) rfl ?_
  refine Finset.prod_congr (by ext; simp) fun t _ => ?_
  induction t using Sym2.ind with | _ u v => rfl

lemma boundB_components (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (p : V → Fin q → ℝ) :
    boundB G W hW p = ∏ c : G.ConnectedComponent,
      boundB (G.induce c.supp) W hW (fun v => p v.val) := by
  classical
  have hd' : ∀ (c : G.ConnectedComponent) (v : c.supp), (G.induce c.supp).degree v = G.degree v.val :=
    fun c v => SimpleGraph.degree_induce_of_neighborSet_subset
      (fun _ h => c.mem_supp_of_adj_mem_supp v.property h)
  have hd : ∀ (c : G.ConnectedComponent) (v : c.supp)
      (h : Fintype ((G.induce c.supp).neighborSet v)),
      @SimpleGraph.degree _ (G.induce c.supp) v h = G.degree v.val := by
    intro c v h
    exact (congrArg (fun t => @SimpleGraph.degree _ (G.induce c.supp) v t)
      (Subsingleton.elim _ _)).trans (hd' c v)
  unfold boundB
  rw [Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [Finset.prod_filter, componentVertices G]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Finset.prod_filter]
    simp_rw [hd]
  · rw [componentEdges G]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun t _ => ?_
    induction t using Sym2.ind with
    | _ u v =>
      simp only [Sym2.map_mk, Sym2.lift_mk, hd]

end PottsFields.PottsLocalFields
