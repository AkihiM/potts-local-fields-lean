module

public import PottsFields.ExpansionGraph

@[expose] public noncomputable section

open scoped Matrix BigOperators Topology
open Filter

namespace PottsFields.PottsLocalFields.Expansion

open Finset
open scoped Classical
variable {V : Type*} {q : ℕ} [Fintype V]

def K (m n : ℕ) := completeBipartiteGraph (Fin m) (Fin n)

def fields (m n : ℕ) (A B : Fin q → ℝ) : Fin m ⊕ Fin n → Fin q → ℝ :=
  Sum.elim (fun _ => A) (fun _ => B)

-- Adapt the edge bijection of Zst_eq_partFunP_Kdd to unequal side lengths.
lemma K_edges (m n : ℕ) (F : Sym2 (Fin m ⊕ Fin n) → ℝ) :
    (∏ e ∈ (K m n).edgeFinset, F e) = ∏ a, ∏ b, F s(Sum.inl a, Sum.inr b) := by
  rw [← Fintype.prod_prod_type']
  symm
  refine Finset.prod_bij (fun ab _ => s(Sum.inl ab.1, Sum.inr ab.2)) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ _
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp [K, completeBipartiteGraph]
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      cases u with
      | inl a => cases v with
        | inl _ => simp [K, completeBipartiteGraph] at he
        | inr b => exact ⟨(a, b), Finset.mem_univ _, rfl⟩
      | inr b => cases v with
        | inl a => exact ⟨(a, b), Finset.mem_univ _, Sym2.eq_swap⟩
        | inr _ => simp [K, completeBipartiteGraph] at he
  · intro ⟨a, b⟩ _; rfl

lemma K_sum (m n : ℕ) (F : Sym2 (Fin m ⊕ Fin n) → ℝ) :
    (∑ e ∈ (K m n).edgeFinset, F e) = ∑ a, ∑ b, F s(Sum.inl a, Sum.inr b) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun ab _ => s(Sum.inl ab.1, Sum.inr ab.2)) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ _
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp [K, completeBipartiteGraph]
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      cases u with
      | inl a => cases v with
        | inl _ => simp [K, completeBipartiteGraph] at he
        | inr b => exact ⟨(a, b), Finset.mem_univ _, rfl⟩
      | inr b => cases v with
        | inl a => exact ⟨(a, b), Finset.mem_univ _, Sym2.eq_swap⟩
        | inr _ => simp [K, completeBipartiteGraph] at he
  · intro ⟨a, b⟩ _; rfl

/-- The biclique identity, with different side lengths and fields. -/
lemma K_part (m n : ℕ) (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (A B : Fin q → ℝ) :
    partFunLoc (K m n) W hW (fields m n A B) = Zst W m n A B := by
  rw [Zst_eq_double_sum]
  unfold partFunLoc
  let : DecidableEq (Fin m ⊕ Fin n) := fun a b => Classical.propDecidable (a = b)
  let e := Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Fin q)
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e (fun σ => (∏ v, fields m n A B v (σ v)) *
    ∏ e ∈ (K m n).edgeFinset, edgeWeight W hW σ e) _ ?_
  intro σ
  rw [K_edges, Fintype.prod_sum_type]
  rfl

lemma K_tri (m n : ℕ) (R : Matrix (Fin q) (Fin q) ℝ)
    (L : Fin m ⊕ Fin n → Fin q → ℝ) : triangleSum (K m n) R L = 0 := by
  unfold triangleSum
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
  cases a <;> cases b <;> cases c <;> simp [K, completeBipartiteGraph]

lemma K_corr (m n : ℕ) (L : V → Fin q → ℝ) (hL : ∀ u, ∑ i, L u i = 1)
    (T : Matrix (Fin q) (Fin q) ℝ) (hT : T.IsSymm) {u v : V} (huv : u ≠ v) :
    (∑ e ∈ (K m n).edgeFinset, correction (fields m n (L u) (L v)) T hT e) =
      (m * n : ℕ) * correction L T hT s(u,v) := by
  have hs : ∀ a, ∑ i, fields m n (L u) (L v) a i = 1 := by
    intro a
    cases a
    · exact hL u
    · exact hL v
  rw [K_sum, corr_eval L hL T hT huv]
  have hc (a : Fin m) (b : Fin n) :=
    corr_eval (fields m n (L u) (L v)) hs T hT (show Sum.inl a ≠ Sum.inr b by simp)
  simp_rw [hc]
  simp only [fields, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, mul_assoc]

end PottsFields.PottsLocalFields.Expansion
