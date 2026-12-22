module

public import PottsFields.ExpansionAvg
public import PottsFields.ExpansionScalar

@[expose] public noncomputable section

open scoped Matrix BigOperators Topology
open Filter

namespace PottsFields.PottsLocalFields.Expansion

open Finset
variable {V : Type*} {q : ℕ} {G : SimpleGraph V} {R : Matrix (Fin q) (Fin q) ℝ}

/-- A nonloop sharing both endpoints with another edge is that edge. -/
lemma outside {e f : Sym2 V} (he : e ∈ G.edgeSet) (hef : e ≠ f) :
    ∃ u v : V, e = s(u,v) ∧ u ∉ f := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases h : u ∈ f
    · exact ⟨v, u, Sym2.eq_swap, fun h' => hef
        ((Sym2.mem_and_mem_iff (G.mem_edgeSet.mp he).ne).mp ⟨h, h'⟩).symm⟩
    · exact ⟨u, v, rfl, h⟩

def Bare (e f g : Sym2 V) : Prop := ∃ u v : V, e = s(u,v) ∧ u ∉ f ∧ u ∉ g

lemma classify {e f g : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (hef : e ≠ f) (heg : e ≠ g) :
    Bare e f g ∨ Bare f e g ∨ ∃ u v w : V, e = s(u,v) ∧ f = s(v,w) ∧ g = s(w,u) := by
  obtain ⟨u, v, rfl, hu⟩ := outside he hef
  by_cases hug : u ∈ g
  · by_cases hvf : v ∈ f
    · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
      have hw : w ∉ s(u,v) := by
        rw [Sym2.mem_iff]
        push Not
        exact ⟨fun h => hu (Sym2.mem_iff.mpr (Or.inr h.symm)),
          (G.mem_edgeSet.mp hf).ne.symm⟩
      by_cases hwg : w ∈ g
      · exact Or.inr (Or.inr ⟨u, v, w, rfl, rfl, (Sym2.mem_and_mem_iff
          (show w ≠ u from fun h => hw (Sym2.mem_iff.mpr (.inl h)))).mp ⟨hwg, hug⟩⟩)
      · exact Or.inr (Or.inl ⟨w, v, Sym2.eq_swap, hw, hwg⟩)
    · exact Or.inl ⟨v, u, Sym2.eq_swap, hvf, fun h => heg
        ((Sym2.mem_and_mem_iff (G.mem_edgeSet.mp he).ne).mp ⟨hug, h⟩).symm⟩
  · exact Or.inl ⟨u, v, rfl, hu, hug⟩

lemma unique {u v w a b c : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (h1 : s(u,v) = s(a,b)) (h2 : s(v,w) = s(b,c)) (h3 : s(w,u) = s(c,a)) :
    a = u ∧ b = v ∧ c = w := by
  simp only [Sym2.eq_iff] at h1 h2 h3
  grind

section
variable [DecidableEq V] [Fintype V] (L : V → Fin q → ℝ) (hL : ∀ u, ∑ i, L u i = 1)
  (hc : ∀ u v, G.Adj u v → ∀ j, L v j ≠ 0 → ∑ i, L u i * R i j = 0)
  (hR : R.IsSymm)

omit [Fintype V] in
lemma outside_eq {T : Matrix (Fin q) (Fin q) ℝ} (hT : T.IsSymm)
    (σ : V → Fin q) (i : Fin q) {u : V} {e : Sym2 V} (hu : u ∉ e) :
    edgeWeight T hT (Function.update σ u i) e = edgeWeight T hT σ e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff, not_or] at hu
    change T (Function.update σ u i a) (Function.update σ u i b) = T (σ a) (σ b)
    rw [Function.update_of_ne (Ne.symm hu.1), Function.update_of_ne (Ne.symm hu.2)]

include hL hc

lemma single_zero {e : Sym2 V} (he : e ∈ G.edgeSet) :
    avg L (fun σ => edgeWeight R hR σ e) = 0 := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    change avg L (fun σ => R (σ u) (σ v)) = 0
    simpa only [mul_one] using
      leaf L hL hc (G.mem_edgeSet.mp he) (fun _ => 1) (fun _ _ => rfl)

lemma mixed_zero {e f : Sym2 V} (he : e ∈ G.edgeSet) (hef : e ≠ f)
    {T : Matrix (Fin q) (Fin q) ℝ} (hT : T.IsSymm) :
    avg L (fun σ => edgeWeight R hR σ e * edgeWeight T hT σ f) = 0 := by
  classical
  obtain ⟨u, v, rfl, hu⟩ := outside he hef
  exact leaf L hL hc (G.mem_edgeSet.mp he) (fun σ => edgeWeight T hT σ f)
    (fun σ i => outside_eq hT σ i hu)

lemma bare_zero {e f g : Sym2 V} (he : e ∈ G.edgeSet) (hh : Bare e f g) :
    avg L (fun σ => edgeWeight R hR σ e * edgeWeight R hR σ f * edgeWeight R hR σ g) = 0 := by
  classical
  obtain ⟨u, v, rfl, hu, hv⟩ := hh
  simp only [mul_assoc]
  exact leaf L hL hc (G.mem_edgeSet.mp he)
    (fun σ => edgeWeight R hR σ f * edgeWeight R hR σ g)
    (fun σ i => by rw [outside_eq hR σ i hu, outside_eq hR σ i hv])

lemma triple_extract {e f g : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (hg : g ∈ G.edgeSet) (hef : e ≠ f) (heg : e ≠ g) :
    avg L (fun σ => edgeWeight R hR σ e * edgeWeight R hR σ f * edgeWeight R hR σ g) =
      ∑ u, ∑ v, ∑ w, if e = s(u,v) ∧ f = s(v,w) ∧ g = s(w,u)
        then tri R (L u) (L v) (L w) else 0 := by
  by_cases ht : ∃ u v w, e = s(u,v) ∧ f = s(v,w) ∧ g = s(w,u)
  · obtain ⟨u, v, w, rfl, rfl, rfl⟩ := ht
    have hu := (G.mem_edgeSet.mp he).ne
    have hv := (G.mem_edgeSet.mp hf).ne
    have hw := (G.mem_edgeSet.mp hg).ne
    have hh (a b c : V) : (s(u,v) = s(a,b) ∧ s(v,w) = s(b,c) ∧ s(w,u) = s(c,a)) ↔
        c = w ∧ b = v ∧ a = u := by
      constructor
      · rintro ⟨h1,h2,h3⟩
        exact ⟨(unique hu hv hw h1 h2 h3).2.2,(unique hu hv hw h1 h2 h3).2.1,
          (unique hu hv hw h1 h2 h3).1⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, rfl⟩
    simp_rw [hh, ite_and]
    simp only [sum_ite_eq', mem_univ, ite_true]
    refine (three L hL u v w hu hv hw (fun i j k => R i j * R j k * R k i)).trans ?_
    simp only [tri, mul_assoc]
  · have hz : (∑ u, ∑ v, ∑ w, if e = s(u,v) ∧ f = s(v,w) ∧ g = s(w,u)
        then tri R (L u) (L v) (L w) else 0) = 0 := by
      refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => sum_eq_zero fun w _ =>
        ite_eq_right fun h => ht ⟨u, v, w, h⟩
    rw [hz]
    rcases classify he hf hef heg with h | h | h
    · exact bare_zero L hL hc hR he h
    · simp_rw [mul_comm (edgeWeight R hR _ e) (edgeWeight R hR _ f)]
      exact bare_zero L hL hc hR hf h
    · exact False.elim (ht h)

omit hL hc [DecidableEq V] in
lemma swap_thrice {α : Type*} (s : Finset α) [DecidableEq α] (F : α → α → α → V → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, ∑ k ∈ (s.erase i).erase j, ∑ u, F i j k u) =
      ∑ u, ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ k ∈ (s.erase i).erase j, F i j k u := by
  rw [sum_comm (s := univ) (t := s)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := univ) (t := s.erase i)]
  exact sum_congr rfl fun j _ => sum_comm

open scoped Classical

lemma triple_avg :
    avg L (fun σ => tripleSum G.edgeFinset (edgeWeight R hR σ)) = triangleSum G R L := by
  simp only [tripleSum, avg_sum]
  have h : (∑ e ∈ G.edgeFinset, ∑ f ∈ G.edgeFinset.erase e, ∑ g ∈ (G.edgeFinset.erase e).erase f,
      avg L (fun σ => edgeWeight R hR σ e * edgeWeight R hR σ f * edgeWeight R hR σ g)) =
      ∑ e ∈ G.edgeFinset, ∑ f ∈ G.edgeFinset.erase e, ∑ g ∈ (G.edgeFinset.erase e).erase f,
        ∑ u, ∑ v, ∑ w, if e = s(u,v) ∧ f = s(v,w) ∧ g = s(w,u)
          then tri R (L u) (L v) (L w) else 0 := by
    refine sum_congr rfl fun e he => sum_congr rfl fun f hf => sum_congr rfl fun g hg => ?_
    rw [mem_erase] at hf
    rw [mem_erase, mem_erase] at hg
    exact triple_extract L hL hc hR (SimpleGraph.mem_edgeFinset.mp he)
      (SimpleGraph.mem_edgeFinset.mp hf.2) (SimpleGraph.mem_edgeFinset.mp hg.2.2)
      hf.1.symm hg.2.1.symm
  rw [h, swap_thrice]
  refine sum_congr rfl fun u _ => ?_
  rw [swap_thrice]
  refine sum_congr rfl fun v _ => ?_
  rw [swap_thrice]
  refine sum_congr rfl fun w _ => ?_
  simp only [ite_and, sum_ite_eq', sum_ite_irrel, sum_const_zero, mem_erase,
    SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  by_cases huv : G.Adj u v
  · by_cases hvw : G.Adj v w
    · by_cases hwu : G.Adj w u
      · have h1 := huv.ne
        have h2 := hvw.ne
        have h3 := hwu.ne
        simp [huv, hvw, hwu, h1, h1.symm, h2.symm, h3, h3.symm]
      · simp [hwu]
    · simp [hvw]
  · simp [huv]

lemma pair_avg {T : Matrix (Fin q) (Fin q) ℝ} (hT : T.IsSymm) :
    avg L (fun σ => crossSum G.edgeFinset (edgeWeight R hR σ) (edgeWeight T hT σ)) = 0 := by
  simp only [crossSum, avg_sum]
  refine sum_eq_zero fun e he => sum_eq_zero fun f hf => ?_
  exact mixed_zero L hL hc hR (SimpleGraph.mem_edgeFinset.mp he) (mem_erase.mp hf).1.symm hT

end
end PottsFields.PottsLocalFields.Expansion
