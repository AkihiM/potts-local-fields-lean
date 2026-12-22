module

public import PottsFields.PottsLocalFields

@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

open scoped Classical
variable {V : Type*} [Fintype V] {q : ℕ}

/-! An exact biclique calculation, also allowing zero activities and
zero entries of the matrix. -/
variable {s t : ℕ}

private lemma biclique_edges (G : SimpleGraph V) (e : (Fin s ⊕ Fin t) ≃ V)
    (he : ∀ x y, G.Adj (e x) (e y) ↔ x.isLeft ≠ y.isLeft) (f : Sym2 V → ℝ) :
    (∏ u ∈ G.edgeFinset, f u) =
      ∏ i : Fin s, ∏ j : Fin t, f s(e (.inl i), e (.inr j)) := by
  rw [← Fintype.prod_prod_type']
  symm
  refine Finset.prod_bij (fun p _ => s(e (.inl p.1),e (.inr p.2))) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ _
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, he]
    exact Ne.symm Bool.false_ne_true
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1,h2⟩|⟨h1,_⟩
    · exact Prod.ext (Sum.inl.inj (e.injective h1)) (Sum.inr.inj (e.injective h2))
    · cases e.injective h1
  · intro a ha
    induction a using Sym2.ind with
    | _ x y =>
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, he] at ha
      rcases x with i|j <;> rcases y with k|l
      · exact (ha rfl).elim
      · exact ⟨(i,l), Finset.mem_univ _, rfl⟩
      · exact ⟨(k,j), Finset.mem_univ _, Sym2.eq_swap⟩
      · exact (ha rfl).elim

private lemma biclique_degrees (G : SimpleGraph V) (e : (Fin s ⊕ Fin t) ≃ V)
    (he : ∀ x y, G.Adj (e x) (e y) ↔ x.isLeft ≠ y.isLeft) :
    (∀ i, G.degree (e (.inl i)) = t) ∧ (∀ j, G.degree (e (.inr j)) = s) := by
  constructor
  · intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine (show (Finset.univ : Finset (Fin t)).card = t by simp).symm.trans ?_
    refine Finset.card_bij (fun j _ => e (.inr j)) (fun j _ => ?_) ?_ ?_
    · rw [SimpleGraph.mem_neighborFinset, he]; exact Ne.symm Bool.false_ne_true
    · intro j _ l _ h; exact Sum.inr.inj (e.injective h)
    · intro v hv
      obtain ⟨x,rfl⟩ := e.surjective v
      rw [SimpleGraph.mem_neighborFinset, he] at hv
      rcases x with k|l
      · exact (hv rfl).elim
      · exact ⟨l, Finset.mem_univ _, rfl⟩
  · intro j
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine (show (Finset.univ : Finset (Fin s)).card = s by simp).symm.trans ?_
    refine Finset.card_bij (fun i _ => e (.inl i)) (fun i _ => ?_) ?_ ?_
    · rw [SimpleGraph.mem_neighborFinset, he]; exact Bool.false_ne_true
    · intro i _ k _ h; exact Sum.inl.inj (e.injective h)
    · intro v hv
      obtain ⟨x,rfl⟩ := e.surjective v
      rw [SimpleGraph.mem_neighborFinset, he] at hv
      rcases x with k|l
      · exact ⟨k, Finset.mem_univ _, rfl⟩
      · exact (hv rfl).elim

lemma partFunLoc_biclique (G : SimpleGraph V) (e : (Fin s ⊕ Fin t) ≃ V)
    (he : ∀ x y, G.Adj (e x) (e y) ↔ x.isLeft ≠ y.isLeft)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (p : V → Fin q → ℝ) (B C : Fin q → ℝ)
    (hB : ∀ i, p (e (.inl i)) = B) (hC : ∀ j, p (e (.inr j)) = C) :
    partFunLoc G W hW p = Zst W s t B C := by
  let E : (V → Fin q) ≃ (Fin s → Fin q) × (Fin t → Fin q) :=
    (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  unfold partFunLoc
  rw [Zst_eq_double_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv E _ _ fun σ => ?_
  rw [← Equiv.prod_comp e (fun v => p v (σ v)), Fintype.prod_sum_type, biclique_edges G e he]
  simp_rw [hB, hC]
  rfl

lemma boundB_biclique (G : SimpleGraph V) (hs : 0 < s) (ht : 0 < t)
    (e : (Fin s ⊕ Fin t) ≃ V) (he : ∀ x y, G.Adj (e x) (e y) ↔ x.isLeft ≠ y.isLeft)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j)
    (p : V → Fin q → ℝ) (hp : ∀ v i, 0 ≤ p v i) (B C : Fin q → ℝ)
    (hB : ∀ i, p (e (.inl i)) = B) (hC : ∀ j, p (e (.inr j)) = C) :
    boundB G W hW p = Zst W s t B C := by
  obtain ⟨dl,dr⟩ := biclique_degrees G e he
  have h0 : (Finset.univ.filter fun v => G.degree v = 0) = ∅ := by
    ext v
    obtain ⟨i|j,rfl⟩ := e.surjective v
    · simp [dl, ht.ne']
    · simp [dr, hs.ne']
  have hn : 0 ≤ Zst W s t B C := by
    rw [← hB ⟨0,hs⟩, ← hC ⟨0,ht⟩]
    exact Zst_nonneg W _ _ _ _ hWn (hp _) (hp _)
  unfold boundB
  rw [h0, Finset.prod_empty, one_mul, biclique_edges G e he]
  simp only [Sym2.lift_mk, dl, dr, hB, hC, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, ← Real.rpow_natCast _ (t*s), ← Real.rpow_mul hn, Nat.cast_mul,
    inv_mul_cancel₀ (by positivity), Real.rpow_one]

lemma edgeless_equality (G : SimpleGraph V) (he : ∀ u v : V, ¬ G.Adj u v)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (p : V → Fin q → ℝ) :
    partFunLoc G W hW p = boundB G W hW p := by
  have hd : ∀ v, G.degree v = 0 := fun v => (G.degree_eq_zero v).mpr (fun w => he v w)
  have hem : G.edgeFinset = ∅ := by
    ext t
    induction t using Sym2.ind with
    | _ u v => rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; simp [he]
  unfold partFunLoc boundB
  simp only [hem, Finset.prod_empty, mul_one, hd, Finset.filter_true]
  rw [Fintype.prod_sum]

end PottsFields.PottsLocalFields
