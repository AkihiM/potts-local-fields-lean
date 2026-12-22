module

public import PottsFields.ExpansionBound

@[expose] public noncomputable section

open scoped Matrix BigOperators Topology
open Filter

namespace PottsFields.PottsLocalFields.Expansion

/-- Centres remove the linear term, pairs, and all the mixed second-order terms.
The remaining singleton correction agrees on the graph and its edge bicliques. -/
theorem violation : Violations := by
  intro V _ q G L W hW R hR S hS heq hL hc ht
  let T : ℝ → Matrix (Fin q) (Fin q) ℝ := fun t i j => (S t i j + S t j i) / 2
  have hT (t : ℝ) : (T t).IsSymm := by
    ext i j
    change (S t j i + S t i j) / 2 = (S t i j + S t j i) / 2
    rw [add_comm]
  have hTc (i j : Fin q) : ContinuousAt (fun t => T t i j) 0 :=
    ((hS i j).add (hS j i)).div_const 2
  have h' : ∀ᶠ t in 𝓝 0, ∀ i j, W t i j = 1 + t * (R i j + t * T t i j) := by
    filter_upwards [heq] with t h i j
    have hij := h j i
    rw [(hW t).apply i j, hR.apply i j] at hij
    unfold T
    linarith [h i j]
  obtain ⟨E, hE, hG⟩ := graph_expansion G L W hW R hR T hT hTc h' hL hc
  obtain ⟨B, hB, hb⟩ := bound_expansion G L W hW R hR T hT hTc h' hL hc
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < triangleSum G R L / 6 + t * (E t - B t) :=
    (show ContinuousAt (fun t => triangleSum G R L / 6 + t * (E t - B t)) 0 by fun_prop).eventually
      (lt_mem_nhds (by simp only [zero_mul, add_zero]; positivity))
  filter_upwards [hG.filter_mono nhdsWithin_le_nhds, hb.filter_mono nhdsWithin_le_nhds,
    hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hg hu hp ht'
  rw [hg]
  apply hu.trans_lt
  have ht0 : 0 < t := ht'
  linarith only [mul_pos (pow_pos ht0 3) hp]

end PottsFields.PottsLocalFields.Expansion
