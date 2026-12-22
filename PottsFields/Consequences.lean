module

public import PottsFields.StabDefs
public import PottsFields.Regular
public import PottsFields.Five

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields

open scoped Classical
variable {V : Type*} [Fintype V] {q d : ℕ}

/-- The introduction's spectral observation, for arbitrary penalties. -/
theorem nonpositive_on_zero_sum (W : Matrix (Fin q) (Fin q) ℝ)
    (hoff : ∀ i j, i ≠ j → W i j = 1) (hd : ∀ i, W i i ≤ 1)
    (x : Fin q → ℝ) (hx : ∑ i, x i = 0) : dotProduct x (W.mulVec x) ≤ 0 := by
  have line (i : Fin q) : W.mulVec x i = (W i i - 1) * x i := by
    calc
      (∑ j, W i j * x j) = ∑ j, (x j + if i = j then (W i i - 1) * x i else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst j; rw [ite_eq_left rfl]; ring
        simp [h, hoff i j h]
      _ = _ := by simp [Finset.sum_add_distrib, hx]
  unfold dotProduct
  refine Finset.sum_nonpos fun i _ => ?_
  rw [line, show x i * ((W i i - 1) * x i) = (W i i - 1) * x i ^ 2 by ring]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd i)) (sq_nonneg _)

namespace Stability

def same (σ : V → Fin q) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => σ u = σ v, fun _ _ => propext eq_comm⟩

def collisions (G : SimpleGraph V) (σ : V → Fin q) :=
  (G.edgeFinset.filter (same σ)).card

/-- The ordinary Potts polynomial (including the constant coefficient at zero). -/
theorem potts_polynomial (G : SimpleGraph V) (q : ℕ) (x : ℝ) :
    partFun G (W q x) (symm q x) = ∑ σ : V → Fin q, x ^ collisions G σ := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_const_one, one_mul, collisions, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v => by_cases h : σ u = σ v <;> simp [edgeWeight, W, same, h]

/-- Proper colourings as a subtype of all spin assignments. -/
theorem proper_count (G : SimpleGraph V) (q : ℕ) :
    partFun G (W q 0) (symm q 0) =
    (Fintype.card {σ : V → Fin q // ∀ u v, G.Adj u v → σ u ≠ σ v} : ℝ) := by
  rw [potts_polynomial, Fintype.card_subtype, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : ∀ u v, G.Adj u v → σ u ≠ σ v
  · have h0 : collisions G σ = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun e he => ?_)
      obtain ⟨he,hs⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ u v => exact h u v (by simpa using he) hs
    rw [ite_eq_left h, h0, pow_zero]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨u,v,ha,hσ⟩ := h
    exact zero_pow (Finset.card_pos.mpr ⟨s(u,v),Finset.mem_filter.mpr
      ⟨by simpa using ha, hσ⟩⟩).ne'

theorem regular_log (G : SimpleGraph V) [Nonempty V] [DecidableRel G.Adj]
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    Real.log (partFun G (W q x) (symm q x)) / Fintype.card V ≤
      Real.log (partFun (completeBipartite d) (W q x) (symm q x)) / (2*d) := by
  have hw (i j : Fin q) : 0 < W q x i j := by unfold W; split <;> positivity
  have hp := partFunP_pos G (W q x) (symm q x) (fun _ => 1) hw (fun _ => one_pos) hq
  have hp' := partFunP_pos (completeBipartite d) (W q x) (symm q x) (fun _ => 1) hw
    (fun _ => one_pos) hq
  have h := potts_regular G hd hreg hq _ (symm q x) off
    (fun i => (hw i i).le) (fun i => by rw [diag]; exact hx'.le) _ (fun _ => zero_le_one)
  have hh := Real.log_le_log (Real.rpow_pos_of_pos hp _) h
  rw [Real.log_rpow hp, Real.log_rpow hp'] at hh
  simpa only [partFun, div_eq_inv_mul, Nat.cast_mul, Nat.cast_ofNat] using hh

end Stability

theorem five_unrestricted (G : SimpleGraph V) :
    ¬ HasTriangle G ↔
    ∀ (W : Matrix (Fin 5) (Fin 5) ℝ) (hW : W.IsSymm) (L : V → Fin 5 → ℝ),
      (∀ i j, 0 < W i j) → (∀ i j, ∑ k, W i k = ∑ k, W j k) → Signature W hW →
      (∀ v i, 0 < L v i) → (∀ v, ∑ i, L v i = 1) →
      partFunLoc G W hW L ≤ boundB G W hW L := by
  constructor
  · intro h W hW L hw _ _ hl _
    exact triangle_free_bound G (fun a b c p r s => h ⟨a,b,c,p,r,s⟩)
      W hW (fun i j => (hw i j).le) L (fun v i => (hl v i).le)
  intro h
  apply (Five.characterization G one_pos one_pos).mpr
  rintro W hW L ⟨hw,_,hr,hi,hl,hs,_⟩
  exact h W hW L hw hr hi hl hs

end PottsFields.PottsLocalFields
