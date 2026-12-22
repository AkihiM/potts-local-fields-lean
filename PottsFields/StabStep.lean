module

public import PottsFields.StabCut

/-! # Loss-preserving maximum-degree deletion (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000


open scoped Classical

/-- The marked edge produces the strict factor. In the last case its
second endpoint was adjacent to a previously deleted vertex. -/
def Marked {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V) (w : V)
    (lam : V → Fin q → ℝ) (x k : ℝ) (u v : {t // t ≠ w}) : Prop :=
  Loss q (G.degree w) x k ∧ G.Adj w u.1 ∧ G.degree u.1 = G.degree w ∧
  lam w = U q ∧ lam u.1 = U q ∧
  ((G.Adj w v.1 ∧ G.degree v.1 = G.degree w ∧ lam v.1 = U q) ∨
   (¬ G.Adj w v.1 ∧ G.degree v.1 = G.degree w - 1 ∧ ∃ i, lam v.1 = row q x i))

lemma step_bound {V : Type*} [Fintype V] {q : ℕ} (hq : 1 ≤ q)
    (G : SimpleGraph V) (w : V) (hdeg_pos : ∀ v, 1 ≤ G.degree v)
    (hmax : ∀ v, G.degree v ≤ G.degree w)
    (lam : V → Fin q → ℝ) (hlam : ∀ v i, 0 ≤ lam v i)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) {k : ℝ}
    (hmark : k = 1 ∨ ∃ u v, (cut G w).Adj u v ∧ Marked G w lam x k u v) :
    ∑ i, lam w i * boundB (cut G w) (W q x) (symm q x) (after G w lam x i)
      ≤ k * boundB G (W q x) (symm q x) lam := by
    let W := Stability.W q x
    let hW := symm q x
    have hWn : ∀ i j, 0 ≤ W i j := wn q hx
    have hoff : ∀ i j, i ≠ j → W i j = 1 := off
    have hdiag0 : ∀ i, 0 ≤ W i i := fun i => hWn i i
    have hdiag1 : ∀ i, W i i ≤ 1 := fun i => by rw [show W i i = x from diag i]; exact hx1.le
    let a : ℕ := G.degree w
    change ∀ v, G.degree v ≤ a at hmax
    have ha_pos : 1 ≤ a := hdeg_pos w
    have ha_rpos : (0 : ℝ) < a := by exact_mod_cast ha_pos
    let V' := {v : V // v ≠ w}
    let G' := cut G w
    have hdeg'_nbr : ∀ u : V', G.Adj w u.1 → G'.degree u = G.degree u.1 - 1 := cut_adj G w
    have hdeg'_non : ∀ u : V', ¬ G.Adj w u.1 → G'.degree u = G.degree u.1 := cut_non G w
    let lam' : Fin q → V' → Fin q → ℝ := fun i u =>
      if G.Adj w u.1 then upd W (lam u.1) i else lam u.1
    have hlam'_nn : ∀ i u j, 0 ≤ lam' i u j := fun i u j => by
      dsimp [lam', upd]; split_ifs
      · exact mul_nonneg (hlam u.1 j) (hWn i j)
      · exact hlam u.1 j
    change ∑ i, lam w i * boundB G' W hW (lam' i) ≤ k * boundB G W hW lam
    -- Affected factors: leaf neighbors of `w` (`Sum.inl u`) and edges of `G'` touching `N(w)` (`Sum.inr e`)
    let leaves : Finset V' := Finset.univ.filter fun u : V' => G.Adj w u.1 ∧ G.degree u.1 = 1
    let touchEdges : Finset (Sym2 V') := G'.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => G.Adj w u.1 ∨ G.Adj w v.1, fun _ _ => by simp [or_comm]⟩ e
    let untouchEdges : Finset (Sym2 V') := G'.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => ¬ (G.Adj w u.1 ∨ G.Adj w v.1), fun _ _ => by simp [or_comm]⟩ e
    let S : Finset (V' ⊕ Sym2 V') := leaves.image Sum.inl ∪ touchEdges.image Sum.inr
    let share : V' ⊕ Sym2 V' → ℝ := fun idx => match idx with
      | Sum.inl _ => (a : ℝ)⁻¹
      | Sum.inr e => Sym2.lift ⟨fun u v =>
          (if G.Adj w u.1 then ((a : ℝ) * (G'.degree u : ℝ))⁻¹ else 0) +
          (if G.Adj w v.1 then ((a : ℝ) * (G'.degree v : ℝ))⁻¹ else 0),
          fun _ _ => by dsimp; ring⟩ e
    let R : V' ⊕ Sym2 V' → Fin q → ℝ := fun idx i => match idx with
      | Sum.inl u => (∑ j : Fin q, upd W (lam u.1) i j) ^ (a : ℝ)
      | Sum.inr e => Sym2.lift ⟨fun u v =>
          Zst W (G'.degree v) (G'.degree u) (lam' i u) (lam' i v) ^
            (((G'.degree u : ℝ) * (G'.degree v : ℝ))⁻¹ / share (Sum.inr s(u, v))),
          fun u v => by
            dsimp [share]; rw [Zst_symm W hW]
            congr 1; ring⟩ e
    let constFac : ℝ := ∏ e ∈ untouchEdges, Sym2.lift ⟨fun u v =>
      Zst W (G.degree v.1) (G.degree u.1) (lam u.1) (lam v.1) ^
        (((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))⁻¹),
      fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ e
    have hconst_nn : 0 ≤ constFac := Finset.prod_nonneg fun e _ => by
      induction e using Sym2.ind with | _ u v =>
        exact Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam u.1) (hlam v.1)) _
    have hshare_pos : ∀ idx ∈ S, 0 < share idx := fun idx hidx => by
      rcases Finset.mem_union.mp hidx with hl | ht
      · rcases Finset.mem_image.mp hl with ⟨u, _, rfl⟩
        exact inv_pos.mpr ha_rpos
      · rcases Finset.mem_image.mp ht with ⟨e, he, rfl⟩
        induction e using Sym2.ind with | _ u v =>
          have ⟨hed, hor⟩ := Finset.mem_filter.mp he
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
          have hdu_pos : 0 < G'.degree u := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨v, (G'.mem_neighborFinset u v).mpr hed⟩
          have hdv_pos : 0 < G'.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u, (G'.mem_neighborFinset v u).mpr hed.symm⟩
          dsimp [share] at hor ⊢
          rcases hor with hu | hv
          · simp only [hu, ite_true]
            exact add_pos_of_pos_of_nonneg (inv_pos.mpr (mul_pos ha_rpos (by exact_mod_cast hdu_pos)))
              (by split_ifs <;> positivity)
          · simp only [hv, ite_true]
            exact add_pos_of_nonneg_of_pos (by split_ifs <;> positivity)
              (inv_pos.mpr (mul_pos ha_rpos (by exact_mod_cast hdv_pos)))
    have hshare_nn : ∀ idx ∈ S, 0 ≤ share idx := fun idx h => (hshare_pos idx h).le
    have hshare_sum : ∑ idx ∈ S, share idx = 1 := by
      have hdisj : Disjoint (leaves.image Sum.inl) (touchEdges.image Sum.inr) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      rw [Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
      have hsum_edges : ∑ e ∈ touchEdges, share (Sum.inr e) =
          ∑ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1 ∧ 2 ≤ G.degree u.1), (a : ℝ)⁻¹ := by
        have hstep : ∀ e ∈ touchEdges, share (Sum.inr e) =
            ∑ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1 ∧ 2 ≤ G.degree u.1),
              if u ∈ e then ((a : ℝ) * (G'.degree u : ℝ))⁻¹ else 0 := by
          intro e he
          induction e using Sym2.ind with | _ u v =>
            have hed := (Finset.mem_filter.mp he).1
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
            have hne : u ≠ v := G'.ne_of_adj hed
            have hdu' : 0 < G'.degree u := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨v, (G'.mem_neighborFinset u v).mpr hed⟩
            have hdv' : 0 < G'.degree v := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨u, (G'.mem_neighborFinset v u).mpr hed.symm⟩
            have h2u : G.Adj w u.1 → 2 ≤ G.degree u.1 := fun ha => by rw [hdeg'_nbr u ha] at hdu'; omega
            have h2v : G.Adj w v.1 → 2 ≤ G.degree v.1 := fun ha => by rw [hdeg'_nbr v ha] at hdv'; omega
            dsimp [share]
            have hinner : (∑ x ∈ Finset.univ.filter (fun x : V' => G.Adj w x.1 ∧ 2 ≤ G.degree x.1),
                  if x ∈ s(u, v) then ((a : ℝ) * (G'.degree x : ℝ))⁻¹ else 0) =
                (∑ x ∈ Finset.univ.filter (fun x : V' => G.Adj w x.1 ∧ 2 ≤ G.degree x.1),
                  ((if x = u then ((a : ℝ) * (G'.degree u : ℝ))⁻¹ else 0) +
                   (if x = v then ((a : ℝ) * (G'.degree v : ℝ))⁻¹ else 0))) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hxu : x = u
              · subst hxu; simp [hne]
              · by_cases hxv : x = v
                · subst hxv; simp [Ne.symm hne]
                · simp [Sym2.mem_iff, hxu, hxv]
            rw [hinner]
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
            congr 1
            · by_cases ha : G.Adj w u.1 <;> simp [ha, h2u]
            · by_cases ha : G.Adj w v.1 <;> simp [ha, h2v]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u hu => ?_
        have ⟨ha, h2⟩ := (Finset.mem_filter.mp hu).2
        have hcnt : (touchEdges.filter fun e => u ∈ e).card = G'.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          symm
          refine Finset.card_bij
            (fun v _ => s(u, v))
            (fun v hv => by
              rw [SimpleGraph.mem_neighborFinset] at hv
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨SimpleGraph.mem_edgeFinset.mpr hv, Or.inl ha⟩, by simp⟩)
            (fun v1 _ v2 _ h => by
              rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
              · exact h2
              · exact h2.trans h1)
            (fun e he => by
              have ⟨ht, hmem⟩ := Finset.mem_filter.mp he
              have hed := (Finset.mem_filter.mp ht).1
              induction e using Sym2.ind with | _ x y =>
                rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
                by_cases hxu : x = u
                · rw [hxu] at hed; exact ⟨y, (G'.mem_neighborFinset u y).mpr hed, by rw [hxu]⟩
                · have hyu : y = u := by rcases Sym2.mem_iff.mp hmem with h | h; exact absurd h.symm hxu; exact h.symm
                  rw [hyu] at hed; exact ⟨x, (G'.mem_neighborFinset u x).mpr hed.symm, by rw [hyu, Sym2.eq_swap]⟩)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
        have hdu_pos : (0 : ℝ) < G'.degree u := by rw [hdeg'_nbr u ha]; exact_mod_cast (by omega : 0 < G.degree u.1 - 1)
        field_simp [ha_rpos.ne', hdu_pos.ne']
      rw [hsum_edges, ← Finset.sum_union (by
        rw [Finset.disjoint_left]; intro u h1 h2
        have a1 := (Finset.mem_filter.mp h1).2.2
        have a2 := (Finset.mem_filter.mp h2).2.2; omega)]
      have hunion : leaves ∪ Finset.univ.filter (fun u : V' => G.Adj w u.1 ∧ 2 ≤ G.degree u.1) =
          Finset.univ.filter (fun u : V' => G.Adj w u.1) := by
        ext u; simp only [leaves, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hdeg_pos u.1
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h1 : G.degree u.1 = 1
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, by omega⟩
      rw [hunion, Finset.sum_const, nsmul_eq_mul]
      have hcard_nbr : (Finset.univ.filter (fun u : V' => G.Adj w u.1)).card = a := by
        rw [show a = (G.neighborFinset w).card from (G.card_neighborFinset_eq_degree w).symm]
        refine Finset.card_bij (fun u _ => u.1)
          (fun u hu => (G.mem_neighborFinset w u.1).mpr (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, (G.ne_of_adj ((G.mem_neighborFinset w v).mp hv)).symm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset w v).mp hv⟩, rfl⟩)
      rw [hcard_nbr, mul_inv_cancel₀ ha_rpos.ne']
    have hR_nn : ∀ idx ∈ S, ∀ i, 0 ≤ R idx i := fun idx _ i => by
      cases idx with
      | inl u => exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hlam u.1 j) (hWn i j)) _
      | inr e => induction e using Sym2.ind with | _ u v =>
          exact Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam'_nn i u) (hlam'_nn i v)) _
    have hB'_eq : ∀ i : Fin q,
        boundB G' W hW (lam' i) = constFac * ∏ idx ∈ S, R idx i ^ share idx := fun i => by
      unfold boundB
      have hdisj : Disjoint (leaves.image Sum.inl) (touchEdges.image Sum.inr) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      rw [Finset.prod_union hdisj,
          Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
      have h1 : (∏ u ∈ Finset.univ.filter (fun u : V' => G'.degree u = 0), ∑ j : Fin q, lam' i u j) =
          ∏ u ∈ leaves, R (Sum.inl u) i ^ share (Sum.inl u) := by
        have hset : Finset.univ.filter (fun u : V' => G'.degree u = 0) = leaves := by
          ext u; simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases ha : G.Adj w u.1
          · rw [hdeg'_nbr u ha]; have := hdeg_pos u.1
            exact ⟨fun h0 => ⟨ha, by omega⟩, fun ⟨_, h1⟩ => by omega⟩
          · rw [hdeg'_non u ha]; have := hdeg_pos u.1
            exact ⟨fun h0 => by omega, fun ⟨ha', _⟩ => absurd ha' ha⟩
        rw [hset]
        refine Finset.prod_congr rfl fun u hu => ?_
        have ha := (Finset.mem_filter.mp hu).2.1
        dsimp [R, share, lam']
        rw [ite_eq_left ha,
            ← Real.rpow_mul (show 0 ≤ ∑ j, upd W (lam u.1) i j from
              Finset.sum_nonneg fun j _ => mul_nonneg (hlam u.1 j) (hWn i j)),
            mul_inv_cancel₀ ha_rpos.ne', Real.rpow_one]
      have hsplitE : G'.edgeFinset = untouchEdges ∪ touchEdges := by
        ext e; rw [Finset.mem_union]
        simp only [untouchEdges, touchEdges, Finset.mem_filter]
        constructor
        · intro he
          by_cases ht : Sym2.lift ⟨fun u v => G.Adj w u.1 ∨ G.Adj w v.1, fun _ _ => propext or_comm⟩ e
          · exact Or.inr ⟨he, ht⟩
          · refine Or.inl ⟨he, ?_⟩
            induction e using Sym2.ind with | _ u v => exact ht
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      have hdisjE : Disjoint untouchEdges touchEdges := by
        rw [Finset.disjoint_left]; intro e h1 h2
        induction e using Sym2.ind with | _ u v =>
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hbound_split :
          boundB G' W hW (lam' i) =
          (∏ u ∈ leaves, R (Sum.inl u) i ^ share (Sum.inl u)) *
          ((∏ e ∈ untouchEdges, Sym2.lift ⟨fun u v =>
            Zst W (G'.degree v) (G'.degree u) (lam' i u) (lam' i v) ^ (((G'.degree u : ℝ) * (G'.degree v : ℝ))⁻¹),
            fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ e) *
           (∏ e ∈ touchEdges, Sym2.lift ⟨fun u v =>
            Zst W (G'.degree v) (G'.degree u) (lam' i u) (lam' i v) ^ (((G'.degree u : ℝ) * (G'.degree v : ℝ))⁻¹),
            fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ e)) := by
        unfold boundB
        refine congrArg₂ (· * ·)
          ((Finset.prod_congr (Finset.ext fun v => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Iff.of_eq (by congr 1)) fun _ _ => rfl).trans h1) ?_
        have hpart : ∀ (inst : Fintype ↑G'.edgeSet) (hG'e : @SimpleGraph.edgeFinset V' G' inst = untouchEdges ∪ touchEdges),
            (∏ e ∈ @SimpleGraph.edgeFinset V' G' inst, Sym2.lift ⟨fun u v =>
              Zst W (@SimpleGraph.degree V' G' v _) (@SimpleGraph.degree V' G' u _) (lam' i u) (lam' i v) ^
                (((@SimpleGraph.degree V' G' u _ : ℝ) * (@SimpleGraph.degree V' G' v _ : ℝ))⁻¹),
              fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ e) =
            (∏ e ∈ untouchEdges, Sym2.lift ⟨fun u v =>
              Zst W (G'.degree v) (G'.degree u) (lam' i u) (lam' i v) ^ (((G'.degree u : ℝ) * (G'.degree v : ℝ))⁻¹),
              fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ e) *
            (∏ e ∈ touchEdges, Sym2.lift ⟨fun u v =>
              Zst W (G'.degree v) (G'.degree u) (lam' i u) (lam' i v) ^ (((G'.degree u : ℝ) * (G'.degree v : ℝ))⁻¹),
              fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ e) := by
          intro inst hG'e
          rw [hG'e, Finset.prod_union hdisjE]
        refine hpart _ ?_
        ext e; simp only [SimpleGraph.mem_edgeFinset]; rw [← SimpleGraph.mem_edgeFinset, hsplitE]
      refine hbound_split.trans ?_
      have h2 : (∏ e ∈ untouchEdges, Sym2.lift ⟨fun u v =>
            Zst W (G'.degree v) (G'.degree u) (lam' i u) (lam' i v) ^ (((G'.degree u : ℝ) * (G'.degree v : ℝ))⁻¹),
            fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ e) =
          constFac := by
        dsimp [constFac]
        refine Finset.prod_congr rfl fun e he => ?_
        induction e using Sym2.ind with | _ u v =>
          have hnot := (Finset.mem_filter.mp he).2
          dsimp at hnot; push Not at hnot
          simp [hdeg'_non u hnot.1, hdeg'_non v hnot.2, lam', hnot.1, hnot.2]
      have h3 : (∏ e ∈ touchEdges, Sym2.lift ⟨fun u v =>
            Zst W (G'.degree v) (G'.degree u) (lam' i u) (lam' i v) ^ (((G'.degree u : ℝ) * (G'.degree v : ℝ))⁻¹),
            fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ e) =
          ∏ e ∈ touchEdges, R (Sum.inr e) i ^ share (Sum.inr e) := by
        refine Finset.prod_congr rfl fun e he => ?_
        have hsp := hshare_pos (Sum.inr e) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
        induction e using Sym2.ind with | _ u v =>
          dsimp [R]
          rw [← Real.rpow_mul (Zst_nonneg W _ _ _ _ hWn (hlam'_nn i u) (hlam'_nn i v)),
              div_mul_cancel₀ _ hsp.ne']
      rw [h2, h3]; ring
    simp_rw [hB'_eq, show ∀ i, lam w i * (constFac * ∏ idx ∈ S, R idx i ^ share idx) =
        constFac * (lam w i * ∏ idx ∈ S, R idx i ^ share idx) from fun i => by ring,
      ← Finset.mul_sum]
    have hhold := weighted_holder S (lam w) (hlam w) R hR_nn share hshare_nn hshare_sum
    refine (mul_le_mul_of_nonneg_left hhold hconst_nn).trans ?_
    -- Bound each factor `(∑_i lam w i * R idx i) ^ share idx` by its edge contributions in `boundB G`
    have hbound_leaf : ∀ u ∈ leaves,
        (∑ i : Fin q, lam w i * R (Sum.inl u) i) ^ share (Sum.inl u) ≤
        Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹) := by
      intro u hu
      have ⟨_, hdu⟩ := (Finset.mem_filter.mp hu).2
      rw [hdu]; dsimp [R, share]; simp only [Nat.cast_one, mul_one]
      apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hlam w i)
        (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hlam u.1 j) (hWn i j)) _)) _ (by positivity)
      unfold Zst
      refine le_of_eq ?_
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q)).symm _ _ fun i => by
        simp [mul_comm (lam u.1 _)]
    have hbound_edge : ∀ u v : V', s(u,v) ∈ touchEdges → ∀ t : ℝ,
        (t = 1 ∨ Marked G w lam x t u v) →
        (∑ i : Fin q, lam w i * R (Sum.inr s(u,v)) i) ^ share (Sum.inr s(u,v)) ≤
        t * Sym2.lift ⟨fun u v =>
          Zst W (G.degree v.1) (G.degree u.1) (lam u.1) (lam v.1) ^ (((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))⁻¹) *
          (if G.Adj w u.1 then Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ) * (G'.degree u : ℝ))⁻¹) else 1) *
          (if G.Adj w v.1 then Zst W (G.degree v.1) a (lam w) (lam v.1) ^ (((a : ℝ) * (G.degree v.1 : ℝ) * (G'.degree v : ℝ))⁻¹) else 1),
          fun u v => by dsimp; rw [Zst_symm W hW, mul_comm (G.degree v.1 : ℝ)]; ring⟩ s(u,v) := by
        intro u v he t ht
        have hed := (Finset.mem_filter.mp he).1
        have hor := (Finset.mem_filter.mp he).2
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
        dsimp at hor
        have hdu' : 0 < G'.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (G'.mem_neighborFinset u v).mpr hed⟩
        have hdv' : 0 < G'.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (G'.mem_neighborFinset v u).mpr hed.symm⟩
        by_cases hu : G.Adj w u.1 <;> by_cases hv : G.Adj w v.1
        · -- Both endpoints adjacent to w: apply `triangle_ineq`!
          have hdu_eq : G'.degree u = G.degree u.1 - 1 := hdeg'_nbr u hu
          have hdv_eq : G'.degree v = G.degree v.1 - 1 := hdeg'_nbr v hv
          have hbu : 2 ≤ G.degree u.1 := by omega
          have hcv : 2 ≤ G.degree v.1 := by omega
          have htri := triangle_ineq hq W hW hoff hdiag0 hdiag1 hbu hcv (hmax u.1) (hmax v.1)
            (lam w) (lam u.1) (lam v.1) (hlam w) (hlam u.1) (hlam v.1)
          rw [← hdu_eq, ← hdv_eq] at htri
          set r1 := G'.degree u
          set s1 := G'.degree v
          have hr1p : (0 : ℝ) < r1 := by exact_mod_cast hdu'
          have hs1p : (0 : ℝ) < s1 := by exact_mod_cast hdv'
          have hsh : share (Sum.inr s(u, v)) = ((r1 : ℝ) + s1) / ((a : ℝ) * r1 * s1) := by
            dsimp [share]; simp only [hu, hv, ite_true]
            rw [show G'.degree u = r1 from rfl, show G'.degree v = s1 from rfl]
            field_simp [ha_rpos.ne', hr1p.ne', hs1p.ne']; ring
          have hexp : ((r1 : ℝ) * s1)⁻¹ / share (Sum.inr s(u, v)) = (a : ℝ) / ((r1 : ℝ) + s1) := by
            rw [hsh]; field_simp [ha_rpos.ne', hr1p.ne', hs1p.ne']
          have hL_eq : (∑ i : Fin q, lam w i * R (Sum.inr s(u, v)) i) =
              ∑ i : Fin q, lam w i * Zst W s1 r1 (upd W (lam u.1) i) (upd W (lam v.1) i) ^ ((a : ℝ) / ((r1 : ℝ) + s1)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [R, lam']; simp only [hu, hv, ite_true]; rw [hexp]
          dsimp; simp only [hu, hv, ite_true]
          rw [hL_eq]
          have hpow := Real.rpow_le_rpow
            (Finset.sum_nonneg fun i _ => mul_nonneg (hlam w i)
              (Real.rpow_nonneg (Zst_nonneg W s1 r1 _ _ hWn
                (fun j => mul_nonneg (hlam u.1 j) (hWn i j))
                (fun j => mul_nonneg (hlam v.1 j) (hWn i j))) _))
            htri (z := share (Sum.inr s(u, v))) (by rw [hsh]; positivity)
          refine (take_loss (k := t) hpow ?_).trans_eq (congrArg (t * ·) ?_)
          · intro ht'
            obtain ⟨hl, _, hdu, hw, hlu, hv'⟩ := ht.resolve_left ht'
            obtain ⟨_, hdv, hlv⟩ := hv'.resolve_right (fun h => h.1 hv)
            have hs : share (Sum.inr s(u,v)) = Stability.share a + Stability.share a := by
              simp only [share, Sym2.lift_mk, hu, hv, ite_true, hdeg'_nbr u hu, hdeg'_nbr v hv, hdu, hdv]
              rfl
            rw [hs, hdu_eq, hdv_eq, hdu, hdv, hw, hlu, hlv]
            exact hl.tri
          rw [hsh,
              Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam u.1)) _)
                                        (Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam v.1)) _))
                            (Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam u.1) (hlam v.1)) _),
              Real.mul_rpow (Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam u.1)) _)
                            (Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam v.1)) _),
              ← Real.rpow_mul (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam u.1)),
              ← Real.rpow_mul (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam v.1)),
              ← Real.rpow_mul (Zst_nonneg W _ _ _ _ hWn (hlam u.1) (hlam v.1)),
              Zst_symm W hW (G.degree v.1) (G.degree u.1) (lam u.1) (lam v.1),
              Zst_symm W hW (G.degree u.1) a (lam w) (lam u.1),
              Zst_symm W hW (G.degree v.1) a (lam w) (lam v.1)]
          have hrs : (r1 : ℝ) + s1 ≠ 0 := by positivity
          have hdu_ne : (G.degree u.1 : ℝ) ≠ 0 := by positivity
          have hdv_ne : (G.degree v.1 : ℝ) ≠ 0 := by positivity
          rw [show ((s1 : ℝ) / ((G.degree u.1 : ℝ) * ((r1 : ℝ) + s1))) * (((r1 : ℝ) + s1) / ((a : ℝ) * r1 * s1)) =
                ((a : ℝ) * (G.degree u.1 : ℝ) * r1)⁻¹ by field_simp [hrs, ha_rpos.ne', hr1p.ne', hs1p.ne', hdu_ne],
              show ((r1 : ℝ) / ((G.degree v.1 : ℝ) * ((r1 : ℝ) + s1))) * (((r1 : ℝ) + s1) / ((a : ℝ) * r1 * s1)) =
                ((a : ℝ) * (G.degree v.1 : ℝ) * s1)⁻¹ by field_simp [hrs, ha_rpos.ne', hr1p.ne', hs1p.ne', hdv_ne],
              show ((a : ℝ) * r1 * s1 / ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ) * ((r1 : ℝ) + s1))) * (((r1 : ℝ) + s1) / ((a : ℝ) * r1 * s1)) =
                ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))⁻¹ by field_simp [hrs, ha_rpos.ne', hr1p.ne', hs1p.ne', hdu_ne, hdv_ne]]
          ring
        · -- Only u adjacent to w: apply `path_ineq`!
          have hdu_eq : G'.degree u = G.degree u.1 - 1 := hdeg'_nbr u hu
          have hdv_eq : G'.degree v = G.degree v.1 := hdeg'_non v hv
          have hbu : 2 ≤ G.degree u.1 := by omega
          have hp := path_ineq W hW hWn (by omega : 1 ≤ G.degree v.1) (hmax v.1) hbu
            (lam w) (lam u.1) (lam v.1) (hlam w) (hlam u.1) (hlam v.1)
          rw [← hdu_eq, ← hdv_eq] at hp
          set r1 := G'.degree u
          set c1 := G'.degree v
          have hr1p : (0 : ℝ) < r1 := by exact_mod_cast hdu'
          have hc1p : (0 : ℝ) < c1 := by exact_mod_cast hdv'
          have hsh : share (Sum.inr s(u, v)) = ((a : ℝ) * r1)⁻¹ := by
            dsimp [share]; simp [hu, hv, r1]
          have hexp : ((r1 : ℝ) * c1)⁻¹ / share (Sum.inr s(u, v)) = (a : ℝ) / c1 := by
            rw [hsh]; field_simp [ha_rpos.ne', hr1p.ne', hc1p.ne']
          have hL_eq : (∑ i : Fin q, lam w i * R (Sum.inr s(u, v)) i) =
              ∑ i : Fin q, lam w i * Zst W c1 r1 (upd W (lam u.1) i) (lam v.1) ^ ((a : ℝ) / c1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [R, lam']; simp only [hu, hv, ite_true, ite_false]; rw [hexp]
          dsimp; simp only [hu, hv, ite_true, ite_false, mul_one]
          rw [hL_eq]
          have hpow := Real.rpow_le_rpow
            (Finset.sum_nonneg fun i _ => mul_nonneg (hlam w i)
              (Real.rpow_nonneg (Zst_nonneg W c1 r1 _ _ hWn
                (fun j => mul_nonneg (hlam u.1 j) (hWn i j)) (hlam v.1)) _))
            hp (z := share (Sum.inr s(u, v))) (by rw [hsh]; positivity)
          refine (take_loss (k := t) hpow ?_).trans_eq (congrArg (t * ·) ?_)
          · intro ht'
            obtain ⟨hl, _, hdu, hw, hlu, hv'⟩ := ht.resolve_left ht'
            obtain ⟨_, hdv, i, hlv⟩ := hv'.resolve_left (fun h => hv h.1)
            have hs : share (Sum.inr s(u,v)) = Stability.share a := by
              rw [hsh, hdu_eq, hdu]; rfl
            rw [hs, hdu_eq, hdv_eq, hdu, hdv, hw, hlu, hlv]
            exact hl.path i
          rw [hsh, Real.mul_rpow (Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam u.1)) _)
                                (Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam u.1) (hlam v.1)) _),
              ← Real.rpow_mul (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam u.1)),
              ← Real.rpow_mul (Zst_nonneg W _ _ _ _ hWn (hlam u.1) (hlam v.1)),
              Zst_symm W hW (G.degree u.1) a (lam w) (lam u.1),
              Zst_symm W hW c1 (G.degree u.1) (lam u.1) (lam v.1),
              hdv_eq]
          have hdu_ne : (G.degree u.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg_pos u.1; omega)
          have hdv_ne : (G.degree v.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg_pos v.1; omega)
          rw [show (G.degree u.1 : ℝ)⁻¹ * ((a : ℝ) * r1)⁻¹ = ((a : ℝ) * (G.degree u.1 : ℝ) * r1)⁻¹ by ring,
              show (a : ℝ) * r1 / ((G.degree v.1 : ℝ) * G.degree u.1) * ((a : ℝ) * r1)⁻¹ =
                ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))⁻¹ by field_simp [ha_rpos.ne', hr1p.ne', hdu_ne, hdv_ne],
              Zst_symm W hW (G.degree u.1) (G.degree v.1) (lam v.1) (lam u.1)]
          dsimp only [r1]; ring
        · -- Only v adjacent to w: symmetric!
          have he1 : t = 1 := ht.resolve_right fun h => hu h.2.1
          rw [he1, one_mul]
          have hdv_eq : G'.degree v = G.degree v.1 - 1 := hdeg'_nbr v hv
          have hdu_eq : G'.degree u = G.degree u.1 := hdeg'_non u hu
          have hbv : 2 ≤ G.degree v.1 := by omega
          have hp := path_ineq W hW hWn (by omega : 1 ≤ G.degree u.1) (hmax u.1) hbv
            (lam w) (lam v.1) (lam u.1) (hlam w) (hlam v.1) (hlam u.1)
          rw [← hdv_eq, ← hdu_eq] at hp
          set r1 := G'.degree v
          set c1 := G'.degree u
          have hr1p : (0 : ℝ) < r1 := by exact_mod_cast hdv'
          have hc1p : (0 : ℝ) < c1 := by exact_mod_cast hdu'
          have hsh : share (Sum.inr s(u, v)) = ((a : ℝ) * r1)⁻¹ := by
            dsimp [share]; simp [hu, hv, r1]
          have hexp : ((c1 : ℝ) * r1)⁻¹ / share (Sum.inr s(u, v)) = (a : ℝ) / c1 := by
            rw [hsh]; field_simp [ha_rpos.ne', hr1p.ne', hc1p.ne']
          have hL_eq : (∑ i : Fin q, lam w i * R (Sum.inr s(u, v)) i) =
              ∑ i : Fin q, lam w i * Zst W c1 r1 (upd W (lam v.1) i) (lam u.1) ^ ((a : ℝ) / c1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [R, lam']; simp only [hu, hv, ite_true, ite_false]
            rw [hexp, Zst_symm W hW r1 c1]
          dsimp; simp only [hu, hv, ite_true, ite_false, mul_one]
          rw [hL_eq]
          have hpow := Real.rpow_le_rpow
            (Finset.sum_nonneg fun i _ => mul_nonneg (hlam w i)
              (Real.rpow_nonneg (Zst_nonneg W c1 r1 _ _ hWn
                (fun j => mul_nonneg (hlam v.1 j) (hWn i j)) (hlam u.1)) _))
            hp (z := share (Sum.inr s(u, v))) (by rw [hsh]; positivity)
          refine hpow.trans_eq ?_
          rw [hsh, Real.mul_rpow (Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam v.1)) _)
                                (Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam v.1) (hlam u.1)) _),
              ← Real.rpow_mul (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam v.1)),
              ← Real.rpow_mul (Zst_nonneg W _ _ _ _ hWn (hlam v.1) (hlam u.1)),
              Zst_symm W hW (G.degree v.1) a (lam w) (lam v.1),
              hdu_eq,
              Zst_symm W hW (G.degree u.1) (G.degree v.1) (lam v.1) (lam u.1)]
          have hdu_ne : (G.degree u.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg_pos u.1; omega)
          have hdv_ne : (G.degree v.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg_pos v.1; omega)
          rw [show (G.degree v.1 : ℝ)⁻¹ * ((a : ℝ) * r1)⁻¹ = ((a : ℝ) * (G.degree v.1 : ℝ) * r1)⁻¹ by ring,
              show (a : ℝ) * r1 / ((G.degree u.1 : ℝ) * G.degree v.1) * ((a : ℝ) * r1)⁻¹ =
                ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))⁻¹ by field_simp [ha_rpos.ne', hr1p.ne', hdu_ne, hdv_ne]]
          dsimp only [r1]; ring
        · exact absurd hor (by simp [hu, hv])
    -- Multiply all bounded factors and assemble `boundB G W hW lam`!
    have hdisjS : Disjoint (leaves.image Sum.inl) (touchEdges.image Sum.inr) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    rw [Finset.prod_union hdisjS,
        Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
    have hprod_l : ∏ u ∈ leaves, (∑ i : Fin q, lam w i * R (Sum.inl u) i) ^ share (Sum.inl u) ≤
        ∏ u ∈ leaves, Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹) := by
      have hf : ∀ u ∈ leaves, 0 ≤ (∑ i : Fin q, lam w i * R (Sum.inl u) i) ^ share (Sum.inl u) :=
        fun u hu => Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hlam w i)
          (hR_nn (Sum.inl u) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)) i)) (share (Sum.inl u))
      have hfg : ∀ u ∈ leaves, (∑ i : Fin q, lam w i * R (Sum.inl u) i) ^ share (Sum.inl u) ≤
          Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹) :=
        fun u hu => hbound_leaf u hu
      generalize leaves = T at hf hfg ⊢
      induction T using Finset.induction_on with
      | empty => simp
      | @insert x T hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        exact mul_le_mul (hfg x (Finset.mem_insert_self x T))
          (ih (fun u hu => hf u (Finset.mem_insert_of_mem hu))
              (fun u hu => hfg u (Finset.mem_insert_of_mem hu)))
          (Finset.prod_nonneg fun u hu => hf u (Finset.mem_insert_of_mem hu))
          (le_trans (hf x (Finset.mem_insert_self x T)) (hfg x (Finset.mem_insert_self x T)))
    have hprod_e : ∏ e ∈ touchEdges, (∑ i : Fin q, lam w i * R (Sum.inr e) i) ^ share (Sum.inr e) ≤
        k * ∏ e ∈ touchEdges, Sym2.lift ⟨fun u v =>
          Zst W (G.degree v.1) (G.degree u.1) (lam u.1) (lam v.1) ^ (((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))⁻¹) *
          (if G.Adj w u.1 then Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ) * (G'.degree u : ℝ))⁻¹) else 1) *
          (if G.Adj w v.1 then Zst W (G.degree v.1) a (lam w) (lam v.1) ^ (((a : ℝ) * (G.degree v.1 : ℝ) * (G'.degree v : ℝ))⁻¹) else 1),
          fun u v => by dsimp; rw [Zst_symm W hW, mul_comm (G.degree v.1 : ℝ)]; ring⟩ e := by
      have hf : ∀ e ∈ touchEdges, 0 ≤ (∑ i : Fin q, lam w i * R (Sum.inr e) i) ^ share (Sum.inr e) :=
        fun e he => Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hlam w i)
          (hR_nn (Sum.inr e) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)) i)) (share (Sum.inr e))
      have hfg : ∀ e ∈ touchEdges, (∑ i : Fin q, lam w i * R (Sum.inr e) i) ^ share (Sum.inr e) ≤
          Sym2.lift ⟨fun u v =>
            Zst W (G.degree v.1) (G.degree u.1) (lam u.1) (lam v.1) ^ (((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))⁻¹) *
            (if G.Adj w u.1 then Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ) * (G'.degree u : ℝ))⁻¹) else 1) *
            (if G.Adj w v.1 then Zst W (G.degree v.1) a (lam w) (lam v.1) ^ (((a : ℝ) * (G.degree v.1 : ℝ) * (G'.degree v : ℝ))⁻¹) else 1),
            fun u v => by dsimp; rw [Zst_symm W hW, mul_comm (G.degree v.1 : ℝ)]; ring⟩ e :=
        fun e he => by
          induction e using Sym2.ind with | _ u v =>
            have h := hbound_edge u v he 1 (Or.inl rfl)
            rw [one_mul] at h
            exact h
      refine product_loss _ _ _ hf hfg ?_
      rcases hmark with he | ⟨u, v, hadj, hm⟩
      · exact Or.inl he
      have he : s(u,v) ∈ touchEdges := Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hadj, Or.inl hm.2.1⟩
      exact Or.inr ⟨_, he, hbound_edge u v he k (Or.inr hm)⟩
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hprod_l hprod_e
      (Finset.prod_nonneg fun e _ => Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hlam w i)
        (hR_nn (Sum.inr e) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, ‹_›, rfl⟩)) i)) _)
      (Finset.prod_nonneg fun u _ => Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam u.1)) _))
      hconst_nn).trans_eq ?_
    rw [mul_left_comm _ k, mul_left_comm _ k]
    refine congrArg (k * ·) ?_
    -- Collect the surviving edges (`untouchEdges ∪ touchEdges`) and deleted edges (`N(w)`)
    let fEdge : Sym2 V' → ℝ := Sym2.lift ⟨fun u v =>
      Zst W (G.degree v.1) (G.degree u.1) (lam u.1) (lam v.1) ^ (((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))⁻¹),
      fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩
    let fDel : V' → ℝ := fun u =>
      if G.Adj w u.1 then Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ) * (G'.degree u : ℝ))⁻¹) else 1
    have hsplit_e : (∏ e ∈ touchEdges, Sym2.lift ⟨fun u v =>
          Zst W (G.degree v.1) (G.degree u.1) (lam u.1) (lam v.1) ^ (((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))⁻¹) *
          (if G.Adj w u.1 then Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ) * (G'.degree u : ℝ))⁻¹) else 1) *
          (if G.Adj w v.1 then Zst W (G.degree v.1) a (lam w) (lam v.1) ^ (((a : ℝ) * (G.degree v.1 : ℝ) * (G'.degree v : ℝ))⁻¹) else 1),
          fun u v => by dsimp; rw [Zst_symm W hW, mul_comm (G.degree v.1 : ℝ)]; ring⟩ e) =
        (∏ e ∈ touchEdges, fEdge e) * (∏ e ∈ touchEdges, Sym2.lift ⟨fun u v => fDel u * fDel v, fun _ _ => mul_comm _ _⟩ e) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => by induction e using Sym2.ind with | _ u v => dsimp [fEdge, fDel]; ring
    rw [hsplit_e]
    have hsurv : constFac * ∏ e ∈ touchEdges, fEdge e = ∏ e ∈ G'.edgeFinset, fEdge e := by
      have hdisjE : Disjoint untouchEdges touchEdges := by
        rw [Finset.disjoint_left]; intro e h1 h2
        induction e using Sym2.ind with | _ u v => exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hsplitE : G'.edgeFinset = untouchEdges ∪ touchEdges := by
        ext e; rw [Finset.mem_union]
        simp only [untouchEdges, touchEdges, Finset.mem_filter]
        constructor
        · intro he
          by_cases ht : Sym2.lift ⟨fun u v => G.Adj w u.1 ∨ G.Adj w v.1, fun _ _ => propext or_comm⟩ e
          · exact Or.inr ⟨he, ht⟩
          · refine Or.inl ⟨he, ?_⟩
            induction e using Sym2.ind with | _ u v => exact ht
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      rw [hsplitE, Finset.prod_union hdisjE]
    have hdel_prod : (∏ e ∈ touchEdges, Sym2.lift ⟨fun u v => fDel u * fDel v, fun _ _ => mul_comm _ _⟩ e) =
        ∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1 ∧ 2 ≤ G.degree u.1),
          Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹) := by
      have hstep : ∀ e ∈ touchEdges, Sym2.lift ⟨fun u v => fDel u * fDel v, fun _ _ => mul_comm _ _⟩ e =
          ∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1 ∧ 2 ≤ G.degree u.1),
            if u ∈ e then fDel u else 1 := fun e he => by
        induction e using Sym2.ind with | _ u v =>
          have hed := (Finset.mem_filter.mp he).1
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
          have hne : u ≠ v := G'.ne_of_adj hed
          have hdu' : 0 < G'.degree u := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨v, (G'.mem_neighborFinset u v).mpr hed⟩
          have hdv' : 0 < G'.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u, (G'.mem_neighborFinset v u).mpr hed.symm⟩
          have h2u : G.Adj w u.1 → 2 ≤ G.degree u.1 := fun ha => by rw [hdeg'_nbr u ha] at hdu'; omega
          have h2v : G.Adj w v.1 → 2 ≤ G.degree v.1 := fun ha => by rw [hdeg'_nbr v ha] at hdv'; omega
          dsimp
          rw [show (∏ x ∈ Finset.univ.filter (fun x : V' => G.Adj w x.1 ∧ 2 ≤ G.degree x.1),
                if x ∈ s(u, v) then fDel x else 1) =
              ∏ x ∈ Finset.univ.filter (fun x : V' => G.Adj w x.1 ∧ 2 ≤ G.degree x.1),
                (if x = u then fDel u else 1) * (if x = v then fDel v else 1) by
            refine Finset.prod_congr rfl fun x _ => ?_
            by_cases hxu : x = u
            · subst hxu; simp [hne]
            · by_cases hxv : x = v
              · subst hxv; simp [Ne.symm hne]
              · simp [Sym2.mem_iff, hxu, hxv]]
          rw [Finset.prod_mul_distrib]
          simp only [Finset.prod_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
          congr 1
          · by_cases ha : G.Adj w u.1 <;> simp [ha, h2u, fDel]
          · by_cases ha : G.Adj w v.1 <;> simp [ha, h2v, fDel]
      rw [Finset.prod_congr rfl hstep, Finset.prod_comm]
      refine Finset.prod_congr rfl fun u hu => ?_
      have ⟨ha, h2⟩ := (Finset.mem_filter.mp hu).2
      have hcnt : (touchEdges.filter fun e => u ∈ e).card = G'.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        symm
        refine Finset.card_bij (fun v _ => s(u, v))
          (fun v hv => by
            have hadj : G'.Adj u v := (G'.mem_neighborFinset u v).mp hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨SimpleGraph.mem_edgeFinset.mpr hadj, Or.inl ha⟩, Sym2.mem_mk_left u v⟩)
          (fun v1 _ v2 _ heq => by
            simp only [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
            · exact h
            · exact h2.trans h1)
          (fun e he => by
            have ⟨ht, hmem⟩ := Finset.mem_filter.mp he
            have hed := (Finset.mem_filter.mp ht).1
            induction e using Sym2.ind with | _ x y =>
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
              rcases Sym2.mem_iff.mp hmem with rfl | rfl
              · exact ⟨y, (G'.mem_neighborFinset u y).mpr hed, rfl⟩
              · exact ⟨x, (G'.mem_neighborFinset u x).mpr hed.symm, Sym2.eq_swap⟩)
      rw [← Finset.prod_filter, Finset.prod_const, hcnt]
      dsimp [fDel]; rw [ite_eq_left ha]
      rw [← Real.rpow_natCast _ (G'.degree u),
          ← Real.rpow_mul (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam u.1))]
      have hdu_pos : (0 : ℝ) < G'.degree u := by rw [hdeg'_nbr u ha]; exact_mod_cast (by omega : 0 < G.degree u.1 - 1)
      congr 1; field_simp [ha_rpos.ne', hdu_pos.ne']
    rw [hdel_prod]
    have hdel_all : (∏ u ∈ leaves, Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹)) *
        (∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1 ∧ 2 ≤ G.degree u.1),
          Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹)) =
        ∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1),
          Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹) := by
      rw [← Finset.prod_union (by
        rw [Finset.disjoint_left]; intro u h1 h2
        have a1 := (Finset.mem_filter.mp h1).2.2
        have a2 := (Finset.mem_filter.mp h2).2.2; omega)]
      congr 1; ext u; simp only [leaves, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hdeg_pos u.1
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases h1 : G.degree u.1 = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    calc constFac * ((∏ u ∈ leaves, Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹)) *
            ((∏ e ∈ touchEdges, fEdge e) *
             ∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1 ∧ 2 ≤ G.degree u.1),
               Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹)))
        = (constFac * ∏ e ∈ touchEdges, fEdge e) *
          ((∏ u ∈ leaves, Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹)) *
           ∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1 ∧ 2 ≤ G.degree u.1),
             Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹)) := by ring
      _ = (∏ e ∈ G'.edgeFinset, fEdge e) *
          ∏ u ∈ Finset.univ.filter (fun u : V' => G.Adj w u.1),
            Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ))⁻¹) := by
          rw [hsurv, hdel_all]
      _ = boundB G W hW lam := by
          unfold boundB
          have hiso_empty : Finset.univ.filter (fun v : V => G.degree v = 0) = ∅ := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            have := hdeg_pos v; omega
          rw [hiso_empty, Finset.prod_empty, one_mul]
          let incW : Finset (Sym2 V) := (G.neighborFinset w).image (fun u => s(w, u))
          let rest : Finset (Sym2 V) := G.edgeFinset \ incW
          have hinc_sub : incW ⊆ G.edgeFinset := fun ed hed => by
            rcases Finset.mem_image.mp hed with ⟨u, hu, rfl⟩
            exact SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset w u).mp hu)
          rw [← Finset.prod_sdiff hinc_sub]
          congr 1
          · refine Finset.prod_bij (fun ed _ => ed.map Subtype.val)
              (fun ed hed => by induction ed using Sym2.ind with | _ u v =>
                simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed ⊢
                refine Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hed, fun hmem => ?_⟩
                rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
                change s(w, x) = s(u.1, v.1) at hx
                simp only [Sym2.eq_iff] at hx
                rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact u.2 h1.symm
                · exact v.2 h1.symm)
              (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)
              (fun ed hed => by induction ed using Sym2.ind with | _ u v =>
                have ⟨he, hni⟩ := Finset.mem_sdiff.mp hed
                rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
                have huw : u ≠ w := fun h => hni (Finset.mem_image.mpr ⟨v, (G.mem_neighborFinset w v).mpr (h ▸ he), by rw [h]⟩)
                have hvw : v ≠ w := fun h => hni (Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset w u).mpr (h ▸ he.symm), by rw [h, Sym2.eq_swap]⟩)
                exact ⟨s(⟨u, huw⟩, ⟨v, hvw⟩), by simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, G', he], rfl⟩)
              (fun ed _ => by induction ed using Sym2.ind with | _ u v => simp [fEdge])
          · rw [Finset.prod_image (fun u1 _ u2 _ h => by
              simp only [Sym2.eq_iff] at h
              rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
              · exact h
              · exact h2.trans h1)]
            refine Finset.prod_bij (fun u hu => u.1)
              (fun u hu => (G.mem_neighborFinset w u.1).mpr (Finset.mem_filter.mp hu).2)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun v hv => ⟨⟨v, (G.ne_of_adj ((G.mem_neighborFinset w v).mp hv)).symm⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset w v).mp hv⟩, rfl⟩)
              (fun u _ => rfl)

lemma step {V : Type*} [Fintype V] {q : ℕ} (hq : 1 ≤ q)
    (G : SimpleGraph V) (w : V) (hdeg_pos : ∀ v, 1 ≤ G.degree v)
    (hmax : ∀ v, G.degree v ≤ G.degree w)
    (lam : V → Fin q → ℝ) (hlam : ∀ v i, 0 ≤ lam v i)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) {k c : ℝ} (hc : 0 ≤ c)
    (hmark : k = 1 ∨ ∃ u v, (cut G w).Adj u v ∧ Marked G w lam x k u v)
    (ih : ∀ i, partFunLoc (cut G w) (W q x) (symm q x) (after G w lam x i) ≤
      c * boundB (cut G w) (W q x) (symm q x) (after G w lam x i)) :
    partFunLoc G (W q x) (symm q x) lam ≤ c * (k * boundB G (W q x) (symm q x) lam) := by
  rw [condition]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (step_bound hq G w hdeg_pos hmax lam hlam hx hx1 hmark) hc)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (ih i) (hlam _ _)

end PottsFields.PottsLocalFields.Stability
