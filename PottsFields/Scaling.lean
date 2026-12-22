module

public import PottsFields.PottsLocalFields
public import PottsFields.ThreeGauge

@[expose] public noncomputable section
open scoped Matrix BigOperators Topology
open Filter
namespace PottsFields.PottsLocalFields

/- Incidence count adapted from the degree-gauge argument. -/
open Classical in
lemma incidence {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) :
          (∏ v : V, ∏ _u ∈ G.neighborFinset v, f v) =
          (∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => f u * f v, fun _ _ => mul_comm _ _⟩ e) := by
        classical
        have hstep : ∀ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v => f u * f v, fun _ _ => mul_comm _ _⟩ e =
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
variable {V : Type*} [Fintype V] {q : ℕ}
lemma loc_scalar (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (L : V → Fin q → ℝ) (a : V → ℝ) :
    partFunLoc G W hW (fun v i => a v * L v i) = (∏ v, a v) * partFunLoc G W hW L := by
  simp only [partFunLoc, Finset.prod_mul_distrib, mul_assoc, Finset.mul_sum]

lemma Zst_scalar (W : Matrix (Fin q) (Fin q) ℝ) (s t : ℕ) (A B : Fin q → ℝ)
    (a b : ℝ) : Zst W s t (fun i => a * A i) (fun i => b * B i) =
    a^s * b^t * Zst W s t A B := by
  rw [Zst_eq_double_sum, Zst_eq_double_sum]
  simp only [Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma bound_scalar (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (hn : ∀ i j, 0 ≤ W i j)
    (L : V → Fin q → ℝ) (hl : ∀ v i, 0 ≤ L v i) (a : V → ℝ) (ha : ∀ v, 0 < a v) :
    boundB G W hW (fun v i => a v * L v i) = (∏ v, a v) * boundB G W hW L := by
  classical
  let b (v : V) := (a v) ^ (G.degree v : ℝ)⁻¹
  have factor : (∏ v, a v) =
      (∏ v ∈ Finset.univ.filter (fun v => G.degree v = 0), a v) *
      ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => b u * b v, fun _ _ => mul_comm _ _⟩ e := by
    rw [← incidence G b, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Finset.prod_const, SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hd : G.degree v = 0
    · simp [hd]
    simp only [hd, ite_false, one_mul, b, ← Real.rpow_natCast, ← Real.rpow_mul (ha v).le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd : (G.degree v : ℝ) ≠ 0), Real.rpow_one]
  unfold boundB
  rw [factor, mul_mul_mul_comm (∏ v ∈ _, a v), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  refine Finset.prod_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have du : 0 < G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr he⟩
    have dv : 0 < G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr he.symm⟩
    simp only [Sym2.lift_mk, Zst_scalar,
      Real.mul_rpow (mul_nonneg (pow_nonneg (ha u).le _) (pow_nonneg (ha v).le _))
        (Zst_nonneg W _ _ _ _ hn (hl u) (hl v)),
      Real.mul_rpow (pow_nonneg (ha u).le _) (pow_nonneg (ha v).le _)]
    simp only [← Real.rpow_natCast, ← Real.rpow_mul (ha u).le, ← Real.rpow_mul (ha v).le, b]
    congr 3 <;> field_simp

end PottsFields.PottsLocalFields
