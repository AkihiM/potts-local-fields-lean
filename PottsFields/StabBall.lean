module

public import PottsFields.StabWitness

/-! # Counting surviving witnesses after deletion (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000


open scoped Classical

variable {V : Type*} [Fintype V]

def ball (G : SimpleGraph V) (w : V) : ℕ → Finset V
  | 0 => {w}
  | n+1 => (ball G w n).biUnion fun v => insert v (G.neighborFinset v)

lemma card_ball (G : SimpleGraph V) {d : ℕ} (hmax : ∀ v, G.degree v ≤ d) (w : V) (n : ℕ) :
    (ball G w n).card ≤ (d+1)^n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball, pow_succ]
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ _ ∈ ball G w n, (d+1) := by
          refine Finset.sum_le_sum fun v _ => ?_
          exact (Finset.card_insert_le _ _).trans (by rw [SimpleGraph.card_neighborFinset_eq_degree]; gcongr; exact hmax v)
         _ = (ball G w n).card * (d+1) := by rw [Finset.sum_const, smul_eq_mul]
         _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma ball_isolate (G : SimpleGraph V) (w : V) (hw : G.degree w = 0) (n : ℕ) :
    ball G w n = {w} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : G.neighborFinset w = ∅ :=
      Finset.card_eq_zero.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hw])
    simp [ball, ih, ht]

private lemma far {G : SimpleGraph V} {v w : V} {n : ℕ} (h : v ∉ ball G w (n+1)) :
    v ∉ ball G w n ∧ ∀ a, G.Adj v a → a ∉ ball G w n := by
  rw [ball] at h
  exact ⟨fun hv => h (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_insert_self _ _⟩),
    fun a ha hv => h (Finset.mem_biUnion.mpr ⟨a,hv,Finset.mem_insert_of_mem
      ((G.mem_neighborFinset _ _).mpr ha.symm)⟩)⟩

private lemma safe {G : SimpleGraph V} {v w : V} (h : v ∉ ball G w 1) :
    v ≠ w ∧ ¬ G.Adj w v := by
  obtain ⟨h1,h2⟩ := far h
  exact ⟨by simpa [ball] using h1, fun h' => h2 w h'.symm (by simp [ball])⟩

private lemma preserve {q d : ℕ} (G : SimpleGraph V) (w : V)
    (lam : V → Fin q → ℝ) (lam' : {t // t ≠ w} → Fin q → ℝ)
    (hlam' : ∀ t, ¬ G.Adj w t.1 → lam' t = lam t.1) {v : V}
    (hv : Good G d lam v) (hf : v ∉ ball G w 4) :
    ∃ v' : {t // t ≠ w}, Good (cut G w) d lam' v' ∧ v'.1 = v := by
  obtain ⟨hvd, hvl, hn, z, u, t, hvz, hzu, hut, hvt, hzd, hud, htd, hzl, hul, htl⟩ := hv
  have hz := (far hf).2 z hvz
  have hu := (far hz).2 u hzu
  have ht := (far hu).2 t hut
  have sv := safe (far (far (far hf).1).1).1
  have sz := safe (far (far hz).1).1
  have su := safe (far hu).1
  have st := safe ht
  let v' : {a // a ≠ w} := ⟨v, sv.1⟩
  let z' : {a // a ≠ w} := ⟨z, sz.1⟩
  let u' : {a // a ≠ w} := ⟨u, su.1⟩
  let t' : {a // a ≠ w} := ⟨t, st.1⟩
  refine ⟨v', ⟨(cut_non G w v' sv.2).trans hvd, (hlam' v' sv.2).trans hvl, ?_,
    z',u',t',hvz,hzu,hut,hvt,(cut_non G w z' sz.2).trans hzd,
    (cut_non G w u' su.2).trans hud, (cut_non G w t' st.2).trans htd,
    (hlam' z' sz.2).trans hzl, (hlam' u' su.2).trans hul, (hlam' t' st.2).trans htl⟩, rfl⟩
  intro a ha
  have hfa := (far hf).2 a.1 ha
  exact (cut_non G w a (safe (far (far hfa).1).1).2).trans (hn a.1 ha)

private lemma survive {q d : ℕ} (G : SimpleGraph V) (w : V)
    (lam : V → Fin q → ℝ) (lam' : {t // t ≠ w} → Fin q → ℝ)
    (hlam' : ∀ t, ¬ G.Adj w t.1 → lam' t = lam t.1) :
    (centers G d lam \ ball G w 4).card ≤ (centers (cut G w) d lam').card := by
  have hsub : centers G d lam \ ball G w 4 ⊆ (centers (cut G w) d lam').image Subtype.val := by
    intro v hv
    obtain ⟨hgood,hfar⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨v',hg,he⟩ := preserve G w lam lam' hlam' (Finset.mem_filter.mp hgood).2 hfar
    exact Finset.mem_image.mpr ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, he⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma survive_one {q d : ℕ} (G : SimpleGraph V) (hmax : ∀ v, G.degree v ≤ d) (w : V)
    (lam : V → Fin q → ℝ) (x : ℝ) (i : Fin q) :
    (centers G d lam).card ≤ (centers (cut G w) d (after G w lam x i)).card + (d+1)^4 := by
  refine Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add
    (survive G w lam (after G w lam x i) ?_) (card_ball G hmax w 4))
  intro t ht; simp [after, ht]

lemma survive_iso {q d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) (w : V)
    (hw : G.degree w = 0) (lam : V → Fin q → ℝ) :
    (centers G d lam).card ≤ (centers (cut G w) d (fun t => lam t.1)).card := by
  have h := survive (d := d) G w lam (fun t => lam t.1) (fun _ _ => rfl)
  have hn : w ∉ centers G d lam := by
    intro hm
    have he := (Finset.mem_filter.mp hm).2.1
    omega
  rwa [ball_isolate G w hw, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hn] at h

end PottsFields.PottsLocalFields.Stability
