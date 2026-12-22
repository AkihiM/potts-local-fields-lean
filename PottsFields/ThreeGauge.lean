module

public import PottsFields.PottsLocalFields

@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

/-! Degree gauges. The incidence argument is adapted from
DoubleCovers.Basic.partFunP_scale_diag (Q102 P2). -/

lemma partFunLoc_scale_diag {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (W W' : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (hW' : W'.IsSymm)
    (a : Fin q → ℝ) (ha : ∀ i j, W' i j = a i * a j * W i j)
    (p : V → Fin q → ℝ) :
    partFunLoc G W' hW' p = partFunLoc G W hW
      (fun v i => by classical exact a i ^ G.degree v * p v i) := by
  classical
  unfold partFunLoc
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod_edge :
      (∏ e ∈ G.edgeFinset, edgeWeight W' hW' σ e) =
      (∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => a (σ u) * a (σ v), fun u v => mul_comm _ _⟩ e) *
      (∏ e ∈ G.edgeFinset, edgeWeight W hW σ e) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      change W' (σ u) (σ v) = (a (σ u) * a (σ v)) * W (σ u) (σ v)
      exact ha _ _
  have hdeg :
      (∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => a (σ u) * a (σ v), fun u v => mul_comm _ _⟩ e) =
      ∏ v : V, a (σ v) ^ G.degree v := by
    have h1 :
        (∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => a (σ u) * a (σ v), fun u v => mul_comm _ _⟩ e) =
        ∏ v : V, ∏ u ∈ G.neighborFinset v, a (σ v) := by
      have hsq : ∀ (f : V → ℝ),
          (∏ v : V, ∏ u ∈ G.neighborFinset v, f v) =
          (∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => f u * f v, fun u v => mul_comm _ _⟩ e) := by
        intro f
        have hstep : ∀ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v => f u * f v, fun u v => mul_comm _ _⟩ e =
            ∏ x ∈ (Finset.univ.filter fun p : V × V => s(p.1, p.2) = e), f x.1 := by
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
            have hne : u ≠ v := G.ne_of_adj he
            have hset : (Finset.univ.filter fun p : V × V => s(p.1, p.2) = s(u, v)) =
                {(u, v), (v, u)} := by
              ext ⟨x, y⟩
              simp
            rw [hset, Finset.prod_pair (fun h => hne (congrArg Prod.fst h))]
            rfl
        rw [Finset.prod_congr rfl hstep]
        rw [← Finset.prod_biUnion]
        · have hunion : G.edgeFinset.biUnion
              (fun e => Finset.univ.filter fun p : V × V => s(p.1, p.2) = e) =
              Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := by
            ext ⟨x, y⟩
            simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          rw [hunion]
          symm
          rw [Finset.prod_sigma' (s := Finset.univ) (t := fun v => G.neighborFinset v)
            (f := fun v _ => f v)]
          refine Finset.prod_bij (fun p _ => (⟨p.1, p.2⟩ : (v : V) × V)) ?_ ?_ ?_ ?_
          · intro ⟨x, y⟩ hxy; simp_all [SimpleGraph.mem_neighborFinset]
          · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; cases h; rfl
          · intro ⟨x, y⟩ hxy; exact ⟨(x, y), by simp_all [SimpleGraph.mem_neighborFinset], rfl⟩
          · intro ⟨x, y⟩ _; rfl
        · intro e₁ _ e₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact hne (hp₁.symm.trans hp₂)
      exact (hsq (fun v => a (σ v))).symm
    rw [h1]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Finset.prod_const, SimpleGraph.card_neighborFinset_eq_degree]
  rw [hprod_edge, ← mul_assoc, hdeg, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => mul_comm _ _

lemma Zst_scale_diag {q : ℕ} (W W' : Matrix (Fin q) (Fin q) ℝ)
    (a : Fin q → ℝ) (ha : ∀ i j, W' i j = a i * a j * W i j)
    (s t : ℕ) (B C : Fin q → ℝ) :
    Zst W' s t B C = Zst W s t (fun i => a i ^ t * B i) (fun i => a i ^ s * C i) := by
  rw [Zst_eq_double_sum, Zst_eq_double_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp_rw [ha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow]
  ring

lemma boundB_scale_diag {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (W W' : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (hW' : W'.IsSymm)
    (a : Fin q → ℝ) (ha : ∀ i j, W' i j = a i * a j * W i j)
    (p : V → Fin q → ℝ) :
    boundB G W' hW' p = boundB G W hW
      (fun v i => by classical exact a i ^ G.degree v * p v i) := by
  classical
  unfold boundB
  congr 1
  · refine Finset.prod_congr rfl fun v hv => ?_
    have hd := (Finset.mem_filter.mp hv).2
    simp [hd]
  · refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      change Zst W' _ _ _ _ ^ (_ : ℝ) = Zst W _ _ _ _ ^ (_ : ℝ)
      rw [Zst_scale_diag W W' a ha]

end PottsFields.PottsLocalFields
