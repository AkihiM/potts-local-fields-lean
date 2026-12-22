module

public import PottsFields.StabUniform

/-! # Conditioning on a single vertex (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000


open scoped Classical

abbrev cut {V : Type*} (G : SimpleGraph V) (w : V) : SimpleGraph {u // u ≠ w} :=
  G.induce {v | v ≠ w}

def after {V : Type*} {q : ℕ} (G : SimpleGraph V) (w : V) (lam : V → Fin q → ℝ)
    (x : ℝ) (i : Fin q) (u : {v // v ≠ w}) : Fin q → ℝ :=
  if G.Adj w u.1 then upd (W q x) (lam u.1) i else lam u.1

lemma after_nn {V : Type*} {q : ℕ} (G : SimpleGraph V) (w : V) {lam : V → Fin q → ℝ}
    (hlam : ∀ v i, 0 ≤ lam v i) {x : ℝ} (hx : 0 ≤ x) (i : Fin q) :
    ∀ u j, 0 ≤ after G w lam x i u j := by
  intro u j
  unfold after; split
  · exact mul_nonneg (hlam _ _) (wn q hx _ _)
  · exact hlam _ _

lemma cut_adj {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) (u : {v // v ≠ w})
    (hadj : G.Adj w u.1) : (cut G w).degree u = G.degree u.1 - 1 := by
  let G' := cut G w
  have hcard_eq : (G'.neighborFinset u).card + 1 = (G.neighborFinset u.1).card := by
    have h1 : (G'.neighborFinset u).image Subtype.val = (G.neighborFinset u.1).erase w := by
      ext x; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨y, hy, he⟩ => he ▸ ⟨y.2, hy⟩, fun ⟨hxw, hx⟩ => ⟨⟨x, hxw⟩, hx, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, h1,
        Finset.card_erase_add_one ((G.mem_neighborFinset u.1 w).mpr hadj.symm)]
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hcard_eq
  change G'.degree u = G.degree u.1 - 1
  omega

lemma cut_non {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) (u : {v // v ≠ w})
    (hna : ¬ G.Adj w u.1) : (cut G w).degree u = G.degree u.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => x.1)
    (fun x hx => by rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => by
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact ⟨⟨x, fun heq => hna (heq ▸ hx.symm)⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hx, rfl⟩)

lemma delete_isolate {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V)
    (hw0 : G.degree w = 0) {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (lam : V → Fin q → ℝ) (hlam : ∀ v i, 0 ≤ lam v i) {c : ℝ}
    (ih : partFunLoc (cut G w) W hW (fun u => lam u.1) ≤
      c * boundB (cut G w) W hW (fun u => lam u.1)) :
    partFunLoc G W hW lam ≤ c * boundB G W hW lam := by
  let V' := {v : V // v ≠ w}
  let G' : SimpleGraph V' := G.induce {v : V | v ≠ w}
  have hdeg' : ∀ u : V', G'.degree u = G.degree u.1 := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => by rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => by
        rw [SimpleGraph.mem_neighborFinset] at hx
        have hxw : x ≠ w := fun heq => by
          have := Finset.card_ne_zero_of_mem ((G.mem_neighborFinset w u.1).mpr (heq ▸ hx.symm))
          rw [SimpleGraph.card_neighborFinset_eq_degree] at this; exact this hw0
        exact ⟨⟨x, hxw⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hx, rfl⟩)
  have hZ_split : partFunLoc G W hW lam =
      (∑ i : Fin q, lam w i) * partFunLoc G' W hW (fun u => lam u.1) := by
    unfold partFunLoc
    let e : Fin q × (V' → Fin q) ≃ (V → Fin q) :=
      { toFun := fun ⟨i, τ⟩ v => if hv : v = w then i else τ ⟨v, hv⟩
        invFun := fun σ => (σ w, fun u => σ u.1)
        left_inv := fun ⟨i, τ⟩ => Prod.ext (dite_eq_left rfl) (funext fun x => by dsimp only; exact dite_eq_right x.2)
        right_inv := fun σ => by ext v; by_cases h : v = w <;> simp [h] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr (by ext τ; simp) fun τ _ => ?_
    have hvp : (∏ v : V, lam v (e (i, τ) v)) = lam w i * ∏ u : V', lam u.1 (τ u) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun v hv => ⟨v, Finset.ne_of_mem_erase hv⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
          (fun v hv => by simp [e, Finset.ne_of_mem_erase hv])
    have hep : (∏ ed ∈ G.edgeFinset, edgeWeight W hW (e (i, τ)) ed) =
        ∏ ed ∈ G'.edgeFinset, edgeWeight W hW τ ed := by
      symm
      refine Finset.prod_bij (fun ed _ => ed.map Subtype.val)
        (fun ed hed => by induction ed using Sym2.ind with | _ u v =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed ⊢; exact hed)
        (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)
        (fun ed hed => by induction ed using Sym2.ind with | _ u v =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
          have huw : u ≠ w := fun h => by
            rw [h] at hed; have := Finset.card_ne_zero_of_mem ((G.mem_neighborFinset w v).mpr hed)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at this; exact this hw0
          have hvw : v ≠ w := fun h => by
            rw [h] at hed; have := Finset.card_ne_zero_of_mem ((G.mem_neighborFinset w u).mpr hed.symm)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at this; exact this hw0
          exact ⟨s(⟨u, huw⟩, ⟨v, hvw⟩), by simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, G', hed], rfl⟩)
        (fun ed _ => by induction ed using Sym2.ind with | _ u v => simp [edgeWeight_mk, e, u.2, v.2])
    rw [hvp, hep]; simp only [mul_assoc]
    refine congrArg (fun z => lam w i * ((∏ u : V', lam u.1 (τ u)) * z)) ?_
    exact Finset.prod_congr (Finset.ext fun ed => by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]) fun _ _ => rfl
  have hB_split : boundB G W hW lam =
      (∑ i : Fin q, lam w i) * boundB G' W hW (fun u => lam u.1) := by
    unfold boundB
    have h1 : (∏ v ∈ Finset.univ.filter (fun v : V => G.degree v = 0), ∑ i : Fin q, lam v i) =
        (∑ i : Fin q, lam w i) *
        ∏ u ∈ Finset.univ.filter (fun u : V' => G'.degree u = 0), ∑ i : Fin q, lam u.1 i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw0⟩)]
      congr 1
      refine Finset.prod_bij (fun v hv => ⟨v, Finset.ne_of_mem_erase hv⟩)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hdeg']; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u hu => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hdeg']; exact (Finset.mem_filter.mp hu).2⟩⟩, rfl⟩)
        (fun _ _ => rfl)
    have h2 : (∏ ed ∈ G.edgeFinset, Sym2.lift ⟨fun u v =>
          Zst W (G.degree v) (G.degree u) (lam u) (lam v) ^ (((G.degree u : ℝ) * (G.degree v : ℝ))⁻¹),
          fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ ed) =
        (∏ ed ∈ G'.edgeFinset, Sym2.lift ⟨fun u v =>
          Zst W (G'.degree v) (G'.degree u) (lam u.1) (lam v.1) ^ (((G'.degree u : ℝ) * (G'.degree v : ℝ))⁻¹),
          fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ ed) := by
      symm
      refine Finset.prod_bij (fun ed _ => ed.map Subtype.val)
        (fun ed hed => by induction ed using Sym2.ind with | _ u v =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed ⊢; exact hed)
        (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)
        (fun ed hed => by induction ed using Sym2.ind with | _ u v =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
          have huw : u ≠ w := fun h => by
            rw [h] at hed; have := Finset.card_ne_zero_of_mem ((G.mem_neighborFinset w v).mpr hed)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at this; exact this hw0
          have hvw : v ≠ w := fun h => by
            rw [h] at hed; have := Finset.card_ne_zero_of_mem ((G.mem_neighborFinset w u).mpr hed.symm)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at this; exact this hw0
          exact ⟨s(⟨u, huw⟩, ⟨v, hvw⟩), by simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, G', hed], rfl⟩)
        (fun ed _ => by induction ed using Sym2.ind with | _ u v => simp [hdeg'])
    rw [h1, h2, mul_assoc]
    refine congrArg ((∑ i : Fin q, lam w i) * ·) ?_
    refine congrArg₂ (· * ·)
      (Finset.prod_congr (Finset.ext fun x => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Iff.of_eq (by congr 1)) fun _ _ => rfl)
      (Finset.prod_congr (Finset.ext fun _ => by simp only [SimpleGraph.mem_edgeFinset]) fun _ _ => rfl)
  rw [hZ_split, hB_split]
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun i _ => hlam w i)

lemma condition {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V)
    {q : ℕ} (x : ℝ) (lam : V → Fin q → ℝ) :
    partFunLoc G (W q x) (symm q x) lam =
      ∑ i : Fin q, lam w i * partFunLoc (cut G w) (W q x) (symm q x) (after G w lam x i) := by
  let W := Stability.W q x
  let hW := symm q x
  let V' := {v : V // v ≠ w}
  let G' : SimpleGraph V' := G.induce {v : V | v ≠ w}
  let lam' : Fin q → V' → Fin q → ℝ := fun i u =>
    if G.Adj w u.1 then upd W (lam u.1) i else lam u.1
  have hZ_split : partFunLoc G W hW lam =
      ∑ i : Fin q, lam w i * partFunLoc G' W hW (lam' i) := by
    unfold partFunLoc
    let e : Fin q × (V' → Fin q) ≃ (V → Fin q) :=
      { toFun := fun ⟨i, τ⟩ v => if hv : v = w then i else τ ⟨v, hv⟩
        invFun := fun σ => (σ w, fun u => σ u.1)
        left_inv := fun ⟨i, τ⟩ => Prod.ext (dite_eq_left rfl) (funext fun x => by dsimp only; exact dite_eq_right x.2)
        right_inv := fun σ => by ext v; by_cases h : v = w <;> simp [h] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr (by ext τ; simp) fun τ _ => ?_
    have hvp : (∏ v : V, lam v (e (i, τ) v)) = lam w i * ∏ u : V', lam u.1 (τ u) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun v hv => ⟨v, Finset.ne_of_mem_erase hv⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
          (fun v hv => by simp [e, Finset.ne_of_mem_erase hv])
    let incW : Finset (Sym2 V) := (G.neighborFinset w).image (fun u => s(w, u))
    let rest : Finset (Sym2 V) := G.edgeFinset \ incW
    have hinc_sub : incW ⊆ G.edgeFinset := fun ed hed => by
      rcases Finset.mem_image.mp hed with ⟨u, hu, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset w u).mp hu)
    have hinc_prod : ∏ ed ∈ incW, edgeWeight W hW (e (i, τ)) ed =
        ∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1), W i (τ u) := by
      rw [Finset.prod_image (fun u1 _ u2 _ h => by
        rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1)]
      refine Finset.prod_bij (fun u hu => ⟨u, (G.ne_of_adj ((G.mem_neighborFinset w u).mp hu)).symm⟩)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset w u).mp hu⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u hu => ⟨u.1, (G.mem_neighborFinset w u.1).mpr (Finset.mem_filter.mp hu).2, rfl⟩)
        (fun u hu => by simp [edgeWeight_mk, e, (G.ne_of_adj ((G.mem_neighborFinset w u).mp hu)).symm])
    have hrest_prod : ∏ ed ∈ rest, edgeWeight W hW (e (i, τ)) ed =
        ∏ ed ∈ G'.edgeFinset, edgeWeight W hW τ ed := by
      symm
      refine Finset.prod_bij (fun ed _ => ed.map Subtype.val)
        (fun ed hed => by induction ed using Sym2.ind with | _ u v =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed ⊢
          refine Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hed, fun hmem => ?_⟩
          rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
          rcases Sym2.eq_iff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact u.2 h1.symm
          · exact v.2 h1.symm)
        (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)
        (fun ed hed => by induction ed using Sym2.ind with | _ u v =>
          have ⟨he, hni⟩ := Finset.mem_sdiff.mp hed
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          have huw : u ≠ w := fun h => hni (Finset.mem_image.mpr ⟨v, (G.mem_neighborFinset w v).mpr (h ▸ he), by rw [h]⟩)
          have hvw : v ≠ w := fun h => hni (Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset w u).mpr (h ▸ he.symm), by rw [h, Sym2.eq_swap]⟩)
          exact ⟨s(⟨u, huw⟩, ⟨v, hvw⟩), by simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, G', he], rfl⟩)
        (fun ed _ => by induction ed using Sym2.ind with | _ u v => simp [edgeWeight_mk, e, u.2, v.2])
    have hep : ∏ ed ∈ G.edgeFinset, edgeWeight W hW (e (i, τ)) ed =
        (∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1), W i (τ u)) *
        (∏ ed ∈ G'.edgeFinset, edgeWeight W hW τ ed) := by
      rw [← Finset.prod_sdiff hinc_sub, mul_comm, hinc_prod, hrest_prod]
    have hlam_eq : ∏ u : V', lam' i u (τ u) =
        (∏ u : V', lam u.1 (τ u)) *
        (∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1), W i (τ u)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : V' => G.Adj w u.1)]
      conv_rhs => rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : V' => G.Adj w u.1)]
      have h1 : ∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1), lam' i u (τ u) =
          (∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1), lam u.1 (τ u)) *
          (∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1), W i (τ u)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun u hu => by simp [lam', upd, (Finset.mem_filter.mp hu).2]
      have h2 : ∏ u ∈ Finset.univ.filter (fun u : V' => ¬ G.Adj w u.1), lam' i u (τ u) =
          ∏ u ∈ Finset.univ.filter (fun u : V' => ¬ G.Adj w u.1), lam u.1 (τ u) :=
        Finset.prod_congr rfl fun u hu => by simp [lam', (Finset.mem_filter.mp hu).2]
      rw [h1, h2]; ring
    rw [hvp, hep, hlam_eq]; simp only [mul_assoc]
    have hG'eq : (∏ ed ∈ G'.edgeFinset, edgeWeight W hW τ ed) =
        ∏ e ∈ @SimpleGraph.edgeFinset V' G' _, edgeWeight W hW τ e :=
      Finset.prod_congr (Finset.ext fun _ => Iff.rfl) fun _ _ => rfl
    exact congrArg _ (congrArg _ (congrArg _ hG'eq))
  exact hZ_split

lemma take_loss {x y k : ℝ} (h : x ≤ y) (h' : k ≠ 1 → x ≤ k * y) : x ≤ k * y := by
  by_cases hk : k = 1
  · rwa [hk, one_mul]
  exact h' hk

lemma product_loss {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {k : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i)
    (h : k = 1 ∨ ∃ i ∈ s, f i ≤ k * g i) :
    ∏ i ∈ s, f i ≤ k * ∏ i ∈ s, g i := by
  rcases h with he | ⟨i, hi, hl⟩
  · rw [he, one_mul]
    exact Finset.prod_le_prod₀ hf hfg
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase s g hi, ← mul_assoc]
  exact mul_le_mul hl (Finset.prod_le_prod₀ (fun _ ht => hf _ (Finset.mem_of_mem_erase ht))
    (fun _ ht => hfg _ (Finset.mem_of_mem_erase ht)))
    (Finset.prod_nonneg fun _ ht => hf _ (Finset.mem_of_mem_erase ht)) ((hf _ hi).trans hl)

end PottsFields.PottsLocalFields.Stability
