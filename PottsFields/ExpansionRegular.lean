module

public import PottsFields.PottsLocalFields
public import Mathlib.Combinatorics.SimpleGraph.Prod

@[expose] public noncomputable section

open scoped Matrix BigOperators Topology
open Filter

namespace PottsFields.PottsLocalFields.Four

open SimpleGraph

/-- Start with a triangle. Each Cartesian product with a single edge adds one
to the degree, and rotating the colours on one layer keeps the colouring proper. -/
theorem regular {d : ℕ} (hd : 2 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree d ∧ ThreeColourable G ∧ HasTriangle G := by
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨Fin 3, inferInstance, ⊤, inferInstance, connected_top, ?_, ⟨id, ?_⟩, ?_⟩
    · exact IsRegularOfDegree.top
    · exact fun _ _ h => h.ne
    · exact ⟨0, 1, 2, by decide⟩
  | succ d _ ih =>
    obtain ⟨V, f, G, dec, hc, hr, ⟨c, hcol⟩, ⟨u,v,w,hu,hv,hw⟩⟩ := ih
    classical
    let H : SimpleGraph Bool := ⊤
    refine ⟨V × Bool, inferInstance, G □ H, inferInstance,
      hc.boxProd connected_top, ?_, ?_, ?_⟩
    · intro x
      rw [degree_boxProd, hr x.1]
      have hh : H.IsRegularOfDegree 1 := IsRegularOfDegree.top
      rw [hh x.2]
    · refine ⟨fun x => c x.1 + (if x.2 then 1 else 0), ?_⟩
      rintro ⟨a, i⟩ ⟨b, j⟩ (⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact fun he => hcol a b h (add_right_cancel he)
      · have hij : i ≠ j := h.ne
        intro he
        have hf : (if i then (1 : Fin 3) else 0) = (if j then 1 else 0) := add_left_cancel he
        cases i <;> cases j <;> simp_all
    · exact ⟨(u,false), (v,false), (w,false), boxProd_adj_left.mpr hu,
        boxProd_adj_left.mpr hv, boxProd_adj_left.mpr hw⟩

end PottsFields.PottsLocalFields.Four
