module

public import PottsFields.Model
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Basic partition lemmas adapted from P2. -/
@[expose] public noncomputable section

namespace PottsFields

open scoped Matrix BigOperators

/-! ### Homomorphism counts and partition functions -/

lemma edgeWeight_mk {V : Type*} {q : ℕ}
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (σ : V → Fin q) (u v : V) :
    edgeWeight W hW σ s(u, v) = W (σ u) (σ v) := rfl

lemma partFunP_nonneg {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (p : Fin q → ℝ)
    (hWn : ∀ i j, 0 ≤ W i j) (hpn : ∀ i, 0 ≤ p i) :
    0 ≤ partFunP G W hW p := by
  classical
  unfold partFunP
  refine Finset.sum_nonneg fun σ _ => mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun v _ => hpn (σ v)
  · refine Finset.prod_nonneg fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v => exact hWn _ _

lemma partFunP_pos {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (p : Fin q → ℝ)
    (hWp : ∀ i j, 0 < W i j) (hpp : ∀ i, 0 < p i) (hq : 0 < q) :
    0 < partFunP G W hW p := by
  classical
  unfold partFunP
  have hne : Nonempty (V → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  refine Finset.sum_pos (fun σ _ => mul_pos ?_ ?_) Finset.univ_nonempty
  · exact Finset.prod_pos fun v _ => hpp (σ v)
  · refine Finset.prod_pos fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v => exact hWp _ _

lemma isRegularOfDegree_completeGraph (d : ℕ)
    [DecidableRel (completeGraph (d + 1)).Adj] :
    (completeGraph (d + 1)).IsRegularOfDegree d := by
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (completeGraph (d + 1)).neighborFinset x = Finset.univ.erase x := by
    ext y; rw [SimpleGraph.mem_neighborFinset]; simp [completeGraph, ne_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega


end PottsFields
