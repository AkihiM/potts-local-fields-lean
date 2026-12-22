module

public import PottsFields.StabBall
public import PottsFields.StabStep
public import PottsFields.Regular

/-! # Exponential stability for regular graphs (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000


open scoped Classical
universe u

private lemma cut_card {V : Type*} [Fintype V] (w : V) :
    Fintype.card {v : V // v ≠ w} < Fintype.card V := by
  simp only [Fintype.card_subtype_compl, Fintype.card_unique]
  have : Nonempty V := ⟨w⟩
  have := Fintype.card_pos (α := V)
  omega

private lemma cut_max {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (hmax : ∀ v, G.degree v ≤ d) (w : V) :
    ∀ u, (cut G w).degree u ≤ d := by
  intro u
  by_cases ha : G.Adj w u.1
  · rw [cut_adj G w u ha]; exact (Nat.sub_le _ _).trans (hmax u.1)
  rw [cut_non G w u ha]; exact hmax u.1

private lemma decay {m N : ℕ} {η c B : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hηc : -η * (N : ℝ) = Real.log c) (hB : 0 ≤ B) :
    Real.exp (-η * ((m - N : ℕ) : ℝ)) * (c * B) ≤ Real.exp (-η * (m : ℝ)) * B := by
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hB
  conv_lhs => rhs; rw [← Real.exp_log hc]
  rw [← Real.exp_add, ← hηc, ← mul_add, Real.exp_le_exp]
  refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hη.le)
  exact_mod_cast (by omega : m ≤ m - N + N)

private lemma B_nn {V : Type*} [Fintype V] {q : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (G : SimpleGraph V) (lam : V → Fin q → ℝ) (hlam : ∀ v i, 0 ≤ lam v i) :
    0 ≤ boundB G (W q x) (symm q x) lam := by
  unfold boundB
  refine mul_nonneg (Finset.prod_nonneg fun v _ => Finset.sum_nonneg fun i _ => hlam v i)
    (Finset.prod_nonneg fun e _ => ?_)
  induction e using Sym2.ind with | _ a b =>
    exact Real.rpow_nonneg (Zst_nonneg _ _ _ _ _ (wn q hx) (hlam a) (hlam b)) _

/-- Two deletions discard at most two radius-four balls of witnesses.
Prove the assertion for any lower bound on the surviving count, so
the same constant can be used in every branch after conditioning. -/
lemma stability_aux {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) {x η c : ℝ}
    (hx : 0 ≤ x) (hx1 : x < 1) (hη : 0 < η)
    (hηc : -η * ((2 * (d+1)^4 : ℕ) : ℝ) = Real.log c)
    (hL : Loss q d x c) :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      (∀ v, G.degree v ≤ d) → ∀ lam : V → Fin q → ℝ, (∀ v i, 0 ≤ lam v i) →
      ∀ m : ℕ, m ≤ (centers G d lam).card →
      partFunLoc G (W q x) (symm q x) lam ≤
        Real.exp (-η * (m : ℝ)) * boundB G (W q x) (symm q x) lam := by
  have hq' : 1 ≤ q := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn hmax lam hlam m hm
    by_cases hm0 : m = 0
    · rw [hm0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
      exact potts_local_fields_bound hq' _ (symm q x) off (fun i => wn q hx i i)
        (fun i => by rw [diag]; exact hx1.le) _ G hn lam hlam
    have hsm : ∀ w : V, Fintype.card {t : V // t ≠ w} < n := fun w => by rw [← hn]; exact cut_card w
    by_cases hi : ∃ v, G.degree v = 0
    · obtain ⟨w,hw⟩ := hi
      exact delete_isolate G w hw _ (symm q x) lam hlam
        (ih _ (hsm w) (cut G w) rfl (cut_max G hmax w) (fun t => lam t.1)
          (fun t => hlam t.1) m (hm.trans (survive_iso hd G w hw lam)))
    push Not at hi
    have hmin : ∀ v, 1 ≤ G.degree v := fun v => Nat.pos_of_ne_zero (hi v)
    let m' := m - 2 * (d+1)^4
    have hdec := decay (m := m) hL.pos hη hηc (B_nn hx G lam hlam)
    refine le_trans ?_ hdec
    have tri : ∀ a b e, G.Adj a b → G.Adj b e → G.Adj a e →
        G.degree a = d → G.degree b = d → G.degree e = d →
        lam a = U q → lam b = U q → lam e = U q →
        partFunLoc G (W q x) (symm q x) lam ≤
          Real.exp (-η * (m' : ℝ)) * (c * boundB G (W q x) (symm q x) lam) := by
      intro a b e hab hbe hae hda hdb hde hla hlb hle
      refine step hq' G a hmin (fun v => (hmax v).trans_eq hda.symm) lam hlam hx hx1
        (Real.exp_pos _).le (Or.inr ⟨⟨b,hab.ne.symm⟩,⟨e,hae.ne.symm⟩,hbe,?_⟩) ?_
      · exact ⟨hda.symm ▸ hL,hab,hdb.trans hda.symm,hla,hlb,Or.inl ⟨hae,hde.trans hda.symm,hle⟩⟩
      intro i
      have hc := survive_one G hmax a lam x i
      exact ih _ (hsm a) (cut G a) rfl (cut_max G hmax a) _ (after_nn G a hlam hx i)
        m' (by unfold m'; omega)
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (centers G d lam).card by omega)
    obtain ⟨hdv,hlv,hnv,z,u,w,hvz,hzu,huw,hvw,hdz,hdu,hdw,hlz,hlu,hlw⟩ :=
      (Finset.mem_filter.mp hv).2
    by_cases hvu : G.Adj v u
    · exact tri v z u hvz hzu hvu hdv hdz hdu hlv hlz hlu
    by_cases hzw : G.Adj z w
    · exact tri z u w hzu huw hzw hdz hdu hdw hlz hlu hlw
    -- An induced path remains. Deleting the far endpoint in the second
    -- step produces the strict path factor for every first spin.
    have hwv : w ≠ v := fun he => hvu (he ▸ huw.symm)
    have huv : u ≠ v := fun he => hvw (he ▸ huw)
    let G₁ := cut G v
    let V₁ := {a : V // a ≠ v}
    let z' : V₁ := ⟨z,hvz.ne.symm⟩
    let u' : V₁ := ⟨u,huv⟩
    let w' : V₁ := ⟨w,hwv⟩
    have hw' : G₁.degree w' = d := (cut_non G v w' hvw).trans hdw
    have hu' : G₁.degree u' = d := (cut_non G v u' hvu).trans hdu
    have hz' : G₁.degree z' = d - 1 := by
      rw [cut_adj G v z' hvz]; exact congrArg (· - 1) hdz
    have hmax' : ∀ a, G₁.degree a ≤ d := cut_max G hmax v
    have hmin' : ∀ a, 1 ≤ G₁.degree a := by
      intro a
      by_cases ha : G.Adj v a.1
      · rw [cut_adj G v a ha, hnv a.1 ha]; omega
      rw [cut_non G v a ha]; exact hmin a.1
    have next : ∀ {T : Type u} [Fintype T] (H : SimpleGraph T), Fintype.card T < n →
        (∀ a, H.degree a ≤ d) → ∀ b (p : T → Fin q → ℝ), (∀ a j, 0 ≤ p a j) →
        m ≤ (centers H d p).card + (d+1)^4 → ∀ j,
        partFunLoc (cut H b) (W q x) (symm q x) (after H b p x j) ≤
          Real.exp (-η * (m' : ℝ)) * boundB (cut H b) (W q x) (symm q x) (after H b p x j) := by
      intro T _ H ht ha b p hp hc j
      have hc' := survive_one H ha b p x j
      exact ih _ ((cut_card b).trans ht) (cut H b) rfl (cut_max H ha b) (after H b p x j)
        (after_nn H b hp hx j) m' (by unfold m'; omega)
    have huw' : u' ≠ w' := fun e => huw.ne (congrArg Subtype.val e)
    have hzw' : z' ≠ w' := by
      intro e
      have he : z = w := congrArg Subtype.val e
      exact hvw (he ▸ hvz)
    refine le_trans (step hq' G v hmin (fun a => (hmax a).trans_eq hdv.symm)
      lam hlam hx hx1 (mul_pos (Real.exp_pos (-η * (m' : ℝ))) hL.pos).le (Or.inl rfl) ?_) ?_
    · intro i
      let lam' := after G v lam x i
      have hw1 : lam' w' = U q := by simp [lam', after, w', hvw, hlw]
      have hu1 : lam' u' = U q := by simp [lam', after, u', hvu, hlu]
      have hz1 : lam' z' = row q x i := by simp [lam', after, z', hvz, hlz, row]
      rw [mul_assoc]
      refine step hq' G₁ w' hmin' (fun a => (hmax' a).trans_eq hw'.symm) lam'
        (after_nn G v hlam hx i) hx hx1 (Real.exp_pos _).le
        (Or.inr ⟨⟨u',huw'⟩,⟨z',hzw'⟩,hzu.symm,?_⟩) ?_
      · exact ⟨hw'.symm ▸ hL,huw.symm,hu'.trans hw'.symm,hw1,hu1,
          Or.inr ⟨fun h => hzw ((show G.Adj w z from h).symm), hz'.trans (congrArg (· - 1) hw'.symm), i,hz1⟩⟩
      intro j
      have hc : (centers G d lam).card ≤ (centers G₁ d lam').card + (d+1)^4 :=
        survive_one G hmax v lam x i
      exact next G₁ (hsm v) hmax' w' lam' (after_nn G v hlam hx i) (hm.trans hc) j
    · rw [one_mul, mul_assoc]

/-- Uniform form of Theorem 4.1, including the endpoint x = 0. -/
theorem stable {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) (K : Set ℝ) (hK : IsCompact K)
    (hK' : K ⊆ Set.Ico 0 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.IsRegularOfDegree d →
      partFun G (W q x) (symm q x) ≤
        Zst (W q x) d d (fun _ => 1) (fun _ => 1) ^ ((Fintype.card V : ℝ) / (2*d)) *
        Real.exp (-η * bad G d) := by
  obtain ⟨c,hc,hc1,hl⟩ := uniform_loss hq hd hK hK'
  let N : ℕ := 2 * (d+1)^4
  have hn : (0 : ℝ) < N := by unfold N; positivity
  let η : ℝ := -Real.log c / N
  have hη : 0 < η := div_pos (neg_pos.mpr (Real.log_neg hc hc1)) hn
  have he : -η * (N : ℝ) = Real.log c := by
    unfold η; rw [neg_div, neg_neg, div_mul_cancel₀ _ hn.ne']
  refine ⟨η,hη,?_⟩
  intro x hx V _ G _ hreg
  have h0 := (hK' hx).1
  have hr : ∀ v (I : Fintype (G.neighborSet v)), @SimpleGraph.degree _ G v I = d := by
    intro v I
    exact (congrArg (fun J => @SimpleGraph.degree _ G v J) (Subsingleton.elim I _)).trans (hreg v)
  have h := stability_aux hq hd h0 (hK' hx).2 hη he (hl x hx) _ G rfl
    (fun v => (hr v _).le) (fun _ => U q) (fun _ _ => zero_le_one) _ (bad_le_centers G hd (fun v => hr v _) q)
  rw [boundB_regular G (by omega : 1 ≤ d) hreg _ _ (wn q h0) (U q) (fun _ => zero_le_one), mul_comm] at h
  exact h

end PottsFields.PottsLocalFields.Stability
