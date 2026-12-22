module

public import PottsFields.ExpansionK

@[expose] public noncomputable section

open scoped Matrix BigOperators Topology
open Filter

namespace PottsFields.PottsLocalFields.Expansion

open Finset
open scoped Classical
variable {V : Type*} {q : ℕ} [Fintype V]

lemma product_upper {ι : Type*} (s : Finset ι) (X M : ι → ℝ → ℝ)
    (hM : ∀ i, ContinuousAt (M i) 0)
    (hh : ∀ i ∈ s, ∃ E : ℝ → ℝ, ContinuousAt E 0 ∧ ∀ᶠ t in 𝓝 0,
      0 ≤ X i t ∧ X i t ≤ 1 + t^2 * M i t + t^4 * E t) :
    ∃ E : ℝ → ℝ, ContinuousAt E 0 ∧ ∀ᶠ t in 𝓝 0,
      0 ≤ ∏ i ∈ s, X i t ∧ (∏ i ∈ s, X i t) ≤ 1 + t^2 * (∑ i ∈ s, M i t) + t^4 * E t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuousAt_const, Eventually.of_forall fun _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A, hA, ha⟩ := hh i (mem_insert_self _ _)
    obtain ⟨B, hB, hb⟩ := ih fun j hj => hh j (mem_insert_of_mem hj)
    let S := fun t => ∑ j ∈ s, M j t
    have hS : ContinuousAt S 0 := csum s (f := M) fun i _ => hM i
    refine ⟨fun t => A t + B t + (M i t + t^2 * A t) * (S t + t^2 * B t), ?_, ?_⟩
    · have := hM i
      fun_prop
    filter_upwards [ha, hb] with t h1 h2
    rw [prod_insert hi, sum_insert hi]
    refine ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)).trans_eq ?_⟩
    dsimp [S]
    ring

def factor (G : SimpleGraph V) (L : V → Fin q → ℝ)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v =>
    (Zst W (G.degree v) (G.degree u) (L u) (L v)) ^
      (((G.degree u : ℝ) * (G.degree v : ℝ))⁻¹), fun u v => by
        dsimp
        rw [Zst_symm W hW, mul_comm]⟩

lemma bound_expansion (G : SimpleGraph V) (L : V → Fin q → ℝ)
    (W : ℝ → Matrix (Fin q) (Fin q) ℝ) (hW : ∀ t, (W t).IsSymm)
    (R : Matrix (Fin q) (Fin q) ℝ) (hR : R.IsSymm)
    (T : ℝ → Matrix (Fin q) (Fin q) ℝ) (hT : ∀ t, (T t).IsSymm)
    (hTc : ∀ i j, ContinuousAt (fun t => T t i j) 0)
    (heq : ∀ᶠ t in 𝓝 0, ∀ i j, W t i j = 1 + t * (R i j + t * T t i j))
    (hL : ∀ u, ∑ i, L u i = 1)
    (hc : ∀ u v, G.Adj u v → ∀ j, L v j ≠ 0 → ∑ i, L u i * R i j = 0) :
    ∃ E : ℝ → ℝ, ContinuousAt E 0 ∧ ∀ᶠ t in 𝓝 0,
      boundB G (W t) (hW t) L ≤
        1 + t ^ 2 * (∑ e ∈ G.edgeFinset, correction L (T t) (hT t) e) + t ^ 4 * E t := by
  suffices ∃ E : ℝ → ℝ, ContinuousAt E 0 ∧ ∀ᶠ t in 𝓝 0,
      0 ≤ ∏ e ∈ G.edgeFinset, factor G L (W t) (hW t) e ∧
      (∏ e ∈ G.edgeFinset, factor G L (W t) (hW t) e) ≤
      1 + t ^ 2 * (∑ e ∈ G.edgeFinset, correction L (T t) (hT t) e) + t ^ 4 * E t by
    obtain ⟨E, hE, he⟩ := this
    refine ⟨E, hE, ?_⟩
    filter_upwards [he] with t ht
    simp only [boundB, hL, prod_const_one, one_mul]
    exact ht.2
  apply product_upper G.edgeFinset (fun e t => factor G L (W t) (hW t) e)
    (fun e t => correction L (T t) (hT t) e) (corr_cont L T hT hTc)
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    let m := G.degree v
    let n := G.degree u
    let C := fields m n (L u) (L v)
    have hC : ∀ a, ∑ i, C a i = 1 := by
      intro a
      cases a
      · exact hL u
      · exact hL v
    have hcc : ∀ a b, (K m n).Adj a b → ∀ j, C b j ≠ 0 → ∑ i, C a i * R i j = 0 := by
      intro a b hab
      cases a <;> cases b
      · simp [K, completeBipartiteGraph] at hab
      · exact hc u v he
      · exact hc v u he.symm
      · simp [K, completeBipartiteGraph] at hab
    obtain ⟨E, hE, h⟩ := graph_expansion (K m n) C W hW R hR T hT hTc heq hC hcc
    have hmn : 0 < m * n := Nat.mul_pos he.degree_pos_right he.degree_pos_left
    let d : ℝ := ↑(m * n)
    have hd : 0 < d := by unfold d; exact_mod_cast hmn
    let M := fun t => correction L (T t) (hT t) s(u,v)
    let Y := fun t : ℝ => 1 + t ^ 2 * (d * M t) + t ^ 4 * E t
    have hM : ContinuousAt M 0 := corr_cont L T hT hTc _
    have hY : ContinuousAt Y 0 := by unfold Y; fun_prop
    have hpos := hY.eventually (Ioi_mem_nhds (show 0 < Y 0 by simp [Y]))
    refine ⟨fun t => E t / d, hE.div_const d, ?_⟩
    filter_upwards [h, hpos] with t ht hy
    unfold C at ht
    rw [K_part, K_tri, K_corr m n L hL (T t) (hT t) he.ne, zero_div, mul_zero, add_zero] at ht
    change 0 < Y t at hy
    change _ = Y t at ht
    have hh : factor G L (W t) (hW t) s(u,v) = (Y t) ^ (d⁻¹) := by
      change Zst (W t) m n (L u) (L v) ^ (((n : ℝ) * (m : ℝ))⁻¹) = _
      rw [ht, mul_comm, ← Nat.cast_mul]
    rw [hh]
    refine ⟨Real.rpow_nonneg hy.le _, (root_upper hy.le hmn).trans_eq ?_⟩
    change 1 + (Y t - 1) / d = 1 + t^2 * M t + t^4 * (E t / d)
    unfold Y
    field_simp
    ring

end PottsFields.PottsLocalFields.Expansion
