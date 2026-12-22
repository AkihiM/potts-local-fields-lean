module

public import PottsFields.FiveMoments
public import PottsFields.NoTriangle
public import PottsFields.Expansion

@[expose] public noncomputable section
open scoped Matrix BigOperators Topology
open Filter
namespace PottsFields.PottsLocalFields.Five

open Role Expansion

/-- No special endpoint can occur twice on a triangle. -/
def Compatible (r s : Role) := r = s → r = rest

def lead (t : ℝ) (r s k : Role) :=
  t ^ (exponent r + exponent s + exponent k - 16) *
    cyc (shape t r) (shape t s) (shape t k)

lemma leading (r s k : Role) (h : Compatible r s) (g : Compatible s k) (f : Compatible k r) :
    16 ≤ exponent r + exponent s + exponent k ∧ 0 ≤ lead 0 r s k := by
  cases r <;> cases s <;> cases k <;>
    norm_num [Compatible, lead, shape, times, base, exponent, cyc] at *

lemma main_coeff : lead 0 left right rest = 3 := by
  norm_num [lead, shape, times, base, exponent, cyc]

lemma law_tri (t : ℝ) (r s k : Role)
    (h : Compatible r s) (g : Compatible s k) (f : Compatible k r) :
    tri (negGram (X t) (Y t)) (law t r) (law t s) (law t k) = t^16 * lead t r s k := by
  rw [moment_tri, shape_eq, shape_eq, shape_eq, cyc_times, ← pow_add, ← pow_add,
    lead, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (leading r s k h g f).1]

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open Classical in
def tag (u v x : V) : Role := if x = u then left else if x = v then right else rest

omit [Fintype V] in
lemma adjacent_compatible {x y : V} (h : G.Adj x y) (u v : V) :
    Compatible (tag u v x) (tag u v y) := by
  classical
  unfold Compatible tag
  split_ifs <;> simp_all

open Classical in
def score (u v : V) (t : ℝ) (x y z : V) :=
  if G.Adj x y ∧ G.Adj y z ∧ G.Adj z x then lead t (tag u v x) (tag u v y) (tag u v z)
  else 0

def total (u v : V) (t : ℝ) := ∑ x, ∑ y, ∑ z, score G u v t x y z

lemma total_cont (u v : V) : ContinuousAt (total G u v) 0 := by
  refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
    tendsto_finsetSum _ fun z _ => ?_
  unfold score
  split
  · exact (continuousAt_id.pow _).tendsto.mul (cont_cyc _ _ _).tendsto
  exact tendsto_const_nhds

lemma total_pos {u v w : V} (h : G.Adj u v) (g : G.Adj v w) (f : G.Adj w u) :
    0 < total G u v 0 := by
  have hn (x y z : V) : 0 ≤ score G u v 0 x y z := by
    unfold score
    split
    · next he =>
        exact (leading _ _ _ (adjacent_compatible G he.1 _ _)
          (adjacent_compatible G he.2.1 _ _) (adjacent_compatible G he.2.2 _ _)).2
    exact le_rfl
  refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg
    fun z _ => hn x y z) ⟨u, Finset.mem_univ _, Finset.sum_pos' (fun y _ =>
      Finset.sum_nonneg fun z _ => hn u y z) ⟨v, Finset.mem_univ _,
        Finset.sum_pos' (fun z _ => hn u v z) ⟨w, Finset.mem_univ _, ?_⟩⟩⟩
  simp [score, h, g, f, tag, h.ne.symm, f.ne, g.ne.symm, main_coeff]

lemma factor (u v : V) (t : ℝ) :
    triangleSum G (negGram (X t) (Y t)) (fun x => law t (tag u v x)) =
    t^16 * total G u v t := by
  classical
  simp only [triangleSum, total, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  unfold score
  split
  · next he =>
      exact law_tri t _ _ _ (adjacent_compatible G he.1 _ _)
        (adjacent_compatible G he.2.1 _ _) (adjacent_compatible G he.2.2 _ _)
  exact (mul_zero _).symm


theorem counterexample (h : HasTriangle G) {ε τ : ℝ} (he : 0 < ε) (ht : 0 < τ) :
    Counterexample G 5 ε τ False := by
  obtain ⟨u,v,w,hu,hv,hw⟩ := h
  let L := fun t x => law t (tag u v x)
  have close : ∀ᶠ t in 𝓝 (0 : ℝ), (t < 1 ∧ 0 < total G u v t) ∧
      ∀ x y, TV (L t x) (L t y) < τ := by
    refine Eventually.and (Eventually.and (gt_mem_nhds one_pos)
      ((total_cont G u v).eventually (lt_mem_nhds (total_pos G hu hv hw)))) ?_
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    exact (Perturb.tv_cont (L := L) (fun a => law_cont (tag u v a)) x y).eventually
      (gt_mem_nhds (by simpa [TV, L, law_zero] using ht))
  obtain ⟨t,tp,_,⟨tl,to'⟩,tc⟩ := RationalEntry.small (close.filter_mono nhdsWithin_le_nhds)
  refine Perturb.construction violation (by decide) G (negGram (X t) (Y t))
    (negGram_symm _ _) (fun z _ => negGram_form _ _ z) (L t)
    (fun x => law_nn tp tl (tag u v x)) (fun x => (law_prop t (tag u v x)).1)
    (fun x _ _ j _ => centered t _ j) ?_ he tc False False.elim
  unfold L
  rw [factor]
  exact mul_pos (pow_pos tp 16) to'

/-- Theorem 5.3 at arbitrary prescribed positive tolerances. -/
theorem characterization {ε τ : ℝ} (he : 0 < ε) (ht : 0 < τ) :
    ¬ HasTriangle G ↔
    ∀ (W : Matrix (Fin 5) (Fin 5) ℝ) (hW : W.IsSymm) (L : V → Fin 5 → ℝ),
      Admissible W hW L ε τ → partFunLoc G W hW L ≤ boundB G W hW L := by
  constructor
  · intro h W hW L ha
    exact triangle_free_bound G (fun u v w a b c => h ⟨u,v,w,a,b,c⟩)
      W hW (fun i j => (ha.1 i j).le) L (fun v i => (ha.2.2.2.2.1 v i).le)
  · intro hall h
    obtain ⟨W,hW,L,ha,hv,_⟩ := counterexample G h he ht
    exact (not_lt_of_ge (hall W hW L ha)) hv

end PottsFields.PottsLocalFields.Five
