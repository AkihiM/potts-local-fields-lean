module

public import PottsFields.StabFinal
public import PottsFields.Equality

@[expose] public noncomputable section
open scoped Matrix BigOperators Topology
open Filter
namespace PottsFields.PottsLocalFields.Stability


/-- Strictness outside the balanced complete bipartite components, including x=0. -/
theorem equality_iff {V : Type*} [Fintype V] {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) :
    partFun G (W q x) (symm q x) = boundB G (W q x) (symm q x) (fun _ _ => 1) ↔
      IsDisjointUnionOfKdd G d := by
  classical
  refine ⟨fun he c => ?_, fun h => union_equality G (by omega) h _ _ (wn q hx.1)⟩
  by_contra h
  have hb : 0 < bad G d := by
    obtain ⟨v,rfl⟩ := c.exists_rep
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨η,hη,hs⟩ := stable hq hd {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  have hs' := hs x rfl G hreg
  rw [he, boundB_regular G (by omega : 1 ≤ d) hreg _ _ (wn q hx.1) _ (fun _ => zero_le_one)] at hs'
  have halt : Real.exp (-η * bad G d) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη) (by exact_mod_cast hb))
  exact (not_lt_of_ge hs') (mul_lt_of_lt_one_right (Real.rpow_pos_of_pos (zpos hq hx.1 d d) _) halt)

end PottsFields.PottsLocalFields.Stability
