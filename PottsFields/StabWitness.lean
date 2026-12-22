module

public import PottsFields.StabCut

/-! # Three-step witnesses for non-biclique vertices (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000


open scoped Classical
variable {V : Type*} [Fintype V]

/-- If every three-step walk returns to the open neighbourhood, the
component is the complete biclique on the two neighbourhoods. -/
lemma component_of_return (G : SimpleGraph V) {d : ℕ} (hd : 2 ≤ d)
    (hreg : ∀ v, G.degree v = d) (v : V)
    (hret : ∀ z u w, G.Adj v z → G.Adj z u → G.Adj u w → G.Adj v w) :
    IsKddComponent G d (G.connectedComponentMk v) := by
  have hcard : ∀ a, (G.neighborFinset a).card = d := fun a => by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg a]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card by rw [hcard]; omega)
  have hvz := (G.mem_neighborFinset _ _).mp hz
  let L := G.neighborFinset z
  let R := G.neighborFinset v
  have left : ∀ a ∈ L, G.neighborFinset a = R := by
    intro a ha
    refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) (by unfold R; rw [hcard, hcard])
    exact (G.mem_neighborFinset _ _).mpr (hret z a b hvz ((G.mem_neighborFinset _ _).mp ha)
      ((G.mem_neighborFinset _ _).mp hb))
  have right : ∀ b ∈ R, G.neighborFinset b = L := by
    intro b hb
    symm
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by unfold L; rw [hcard, hcard])
    exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset a b).mp (by rw [left _ ha]; exact hb)).symm
  have dis : ∀ a ∈ L, a ∉ R := by
    intro a ha hb
    rw [← left a ha] at hb
    exact (G.ne_of_adj ((G.mem_neighborFinset _ _).mp hb)) rfl
  let C := G.connectedComponentMk v
  have supp : ∀ a, a ∈ C.supp ↔ a ∈ L ∨ a ∈ R := by
    intro a
    change G.connectedComponentMk a = G.connectedComponentMk v ↔ _
    rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]
    constructor
    · rw [SimpleGraph.reachable_iff_reflTransGen]
      intro hr
      induction hr with
      | refl => exact Or.inl ((G.mem_neighborFinset _ _).mpr hvz.symm)
      | tail _ ha ih =>
        rcases ih with h | h
        · exact Or.inr (by rw [← left _ h]; exact (G.mem_neighborFinset _ _).mpr ha)
        · exact Or.inl (by rw [← right _ h]; exact (G.mem_neighborFinset _ _).mpr ha)
    · rintro (ha|ha)
      · exact hvz.reachable.trans ((G.mem_neighborFinset _ _).mp ha).reachable
      · exact ((G.mem_neighborFinset _ _).mp ha).reachable
  let eL : Fin d ≃ L := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard _)).symm
  let eR : Fin d ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard _)).symm
  let f : Fin d ⊕ Fin d → C.supp
    | Sum.inl i => ⟨(eL i).val, (supp _).mpr (Or.inl (eL i).property)⟩
    | Sum.inr i => ⟨(eR i).val, (supp _).mpr (Or.inr (eR i).property)⟩
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (eL.injective (Subtype.ext (congrArg (fun t : C.supp => t.val) he)))
    · have h : (eL i).val = (eR j).val := congrArg Subtype.val he
      exact False.elim (dis _ (eL i).property (by rw [h]; exact (eR j).property))
    · have h : (eL j).val = (eR i).val := congrArg Subtype.val he.symm
      exact False.elim (dis _ (eL j).property (by rw [h]; exact (eR i).property))
    · exact congrArg Sum.inr (eR.injective (Subtype.ext (congrArg (fun t : C.supp => t.val) he)))
  have surj : Function.Surjective f := by
    rintro ⟨a,ha⟩
    rcases (supp a).mp ha with h|h
    · exact ⟨Sum.inl (eL.symm ⟨a,h⟩), Subtype.ext (congrArg (fun t : L => t.val) (eL.apply_symm_apply ⟨a,h⟩))⟩
    · exact ⟨Sum.inr (eR.symm ⟨a,h⟩), Subtype.ext (congrArg (fun t : R => t.val) (eR.apply_symm_apply ⟨a,h⟩))⟩
  suffices h : Nonempty (completeBipartite d ≃g G.induce C.supp) from ⟨h.some.symm⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f ⟨inj,surj⟩, map_rel_iff' := ?_ }⟩
  intro x y
  change G.Adj (f x).1 (f y).1 ↔ x.isLeft ≠ y.isLeft
  rw [← SimpleGraph.mem_neighborFinset]
  rcases x with i|i <;> rcases y with j|j
  · simp [f, left _ (eL i).property, dis _ (eL j).property]
  · simp [f, left _ (eL i).property]
  · simp [f, right _ (eR i).property]
  · have h : (eR j).val ∉ L := fun hl => dis _ hl (eR j).property
    simp [f, right _ (eR i).property, h]

/-- A witness is a three-step walk leaving the open neighbourhood, with
its four vertices and the first neighbourhood still at their initial degree.
The walk may close up to a triangle. -/
def Good {q : ℕ} (G : SimpleGraph V) (d : ℕ) (lam : V → Fin q → ℝ) (v : V) : Prop :=
  G.degree v = d ∧ lam v = U q ∧ (∀ a, G.Adj v a → G.degree a = d) ∧
  ∃ z u w, G.Adj v z ∧ G.Adj z u ∧ G.Adj u w ∧ ¬ G.Adj v w ∧
    G.degree z = d ∧ G.degree u = d ∧ G.degree w = d ∧
    lam z = U q ∧ lam u = U q ∧ lam w = U q

def centers {q : ℕ} (G : SimpleGraph V) (d : ℕ) (lam : V → Fin q → ℝ) : Finset V :=
  Finset.univ.filter (Good G d lam)

lemma bad_le_centers (G : SimpleGraph V) {d : ℕ} (hd : 2 ≤ d)
    (hreg : ∀ v, G.degree v = d) (q : ℕ) : bad G d ≤ (centers G d (fun _ => U q)).card := by
  refine Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreg v,
    rfl, fun a _ => hreg a, ?_⟩
  by_contra! h
  apply (Finset.mem_filter.mp hv).2
  refine component_of_return G hd hreg v fun z u w hvz hzu huw => ?_
  by_contra hn
  have hh := h z u w hvz hzu huw hn (hreg z) (hreg u) (hreg w) rfl rfl
  exact hh rfl

end PottsFields.PottsLocalFields.Stability
