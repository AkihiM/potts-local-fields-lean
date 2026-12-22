module

public import PottsFields.ExpansionClass

@[expose] public noncomputable section

open scoped Matrix BigOperators Topology
open Filter

namespace PottsFields.PottsLocalFields.Expansion

open Finset
open scoped Classical
variable {V : Type*} {q : ℕ} [Fintype V]

def correction (L : V → Fin q → ℝ) (T : Matrix (Fin q) (Fin q) ℝ) (hT : T.IsSymm)
    (e : Sym2 V) := avg L (fun σ => edgeWeight T hT σ e)

lemma corr_eval (L : V → Fin q → ℝ) (hL : ∀ u, ∑ i, L u i = 1) (T : Matrix (Fin q) (Fin q) ℝ)
    (hT : T.IsSymm) {u v : V} (huv : u ≠ v) :
    correction L T hT s(u,v) = ∑ i, ∑ j, L u i * L v j * T i j :=
  two L hL u v huv (fun i j => T i j)

lemma corr_cont (L : V → Fin q → ℝ) (T : ℝ → Matrix (Fin q) (Fin q) ℝ)
    (hT : ∀ t, (T t).IsSymm) (hTc : ∀ i j, ContinuousAt (fun t => T t i j) 0) (e : Sym2 V) :
    ContinuousAt (fun t => correction L (T t) (hT t) e) 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    exact csum univ (f := fun (σ : V → Fin q) t => (∏ x, L x (σ x)) * T t (σ u) (σ v)) fun σ _ =>
      continuousAt_const.mul (hTc _ _)

lemma graph_expansion (G : SimpleGraph V) (L : V → Fin q → ℝ)
    (W : ℝ → Matrix (Fin q) (Fin q) ℝ) (hW : ∀ t, (W t).IsSymm)
    (R : Matrix (Fin q) (Fin q) ℝ) (hR : R.IsSymm)
    (T : ℝ → Matrix (Fin q) (Fin q) ℝ) (hT : ∀ t, (T t).IsSymm)
    (hTc : ∀ i j, ContinuousAt (fun t => T t i j) 0)
    (heq : ∀ᶠ t in 𝓝 0, ∀ i j, W t i j = 1 + t * (R i j + t * T t i j))
    (hL : ∀ u, ∑ i, L u i = 1)
    (hc : ∀ u v, G.Adj u v → ∀ j, L v j ≠ 0 → ∑ i, L u i * R i j = 0) :
    ∃ E : ℝ → ℝ, ContinuousAt E 0 ∧ ∀ᶠ t in 𝓝 0,
      partFunLoc G (W t) (hW t) L =
        1 + t ^ 2 * (∑ e ∈ G.edgeFinset, correction L (T t) (hT t) e)
          + t ^ 3 * (triangleSum G R L / 6) + t ^ 4 * E t := by
  have hg (σ : V → Fin q) (e : Sym2 V) :
      ContinuousAt (fun t => edgeWeight (T t) (hT t) σ e) 0 := by
    induction e using Sym2.ind with | _ u v => exact hTc (σ u) (σ v)
  choose E hE he using fun σ : V → Fin q => third_order G.edgeFinset
    (edgeWeight R hR σ) (fun t => edgeWeight (T t) (hT t) σ) (hg σ)
  refine ⟨fun t => avg L (fun σ => E σ t), ?_, ?_⟩
  · exact csum univ (f := fun (σ : V → Fin q) t => (∏ v, L v (σ v)) * E σ t) fun σ _ =>
      continuousAt_const.mul (hE σ)
  filter_upwards [heq] with t ht
  have hew (σ : V → Fin q) (e : Sym2 V) :
      edgeWeight (W t) (hW t) σ e =
        1 + t * (edgeWeight R hR σ e + t * edgeWeight (T t) (hT t) σ e) := by
    induction e using Sym2.ind with | _ u v => exact ht (σ u) (σ v)
  have hz : avg L (fun σ => ∑ e ∈ G.edgeFinset, edgeWeight R hR σ e) = 0 := by
    rw [avg_sum]
    exact sum_eq_zero fun _ he' => single_zero L hL hc hR (SimpleGraph.mem_edgeFinset.mp he')
  have hp : avg L (fun σ => pairSum G.edgeFinset (edgeWeight R hR σ)) = 0 :=
    pair_avg L hL hc hR hR
  change avg L (fun σ => ∏ e ∈ G.edgeFinset, edgeWeight (W t) (hW t) σ e) = _
  simp_rw [hew, he]
  rw [avg_add, avg_add, avg_add, avg_add, avg_const L hL, avg_mul, avg_mul, avg_mul, avg_mul,
    hz, avg_add, avg_add, avg_div, hp, pair_avg L hL hc hR, avg_div, triple_avg L hL hc hR, avg_sum]
  simp only [mul_zero, zero_div, zero_add, add_zero]
  rfl

end PottsFields.PottsLocalFields.Expansion
