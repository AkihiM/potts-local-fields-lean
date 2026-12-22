module

public import PottsFields.Perturb
public import PottsFields.Expansion
public import PottsFields.ExpansionRegular

@[expose] public noncomputable section

open scoped Matrix BigOperators Topology
open Filter

namespace PottsFields.PottsLocalFields.Four

open Expansion RationalEntry

def f (p : ℝ) (i : Fin 4) := if i = 0 then -p else 1-p

/-- Rank one on the supports at adjacent vertices. The diagonal correction
makes the quadratic form nonpositive on the zero-sum subspace. -/
def R (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => f p i * f p j - if i = j ∧ i ≠ 0 then 3 else 0

lemma sym (p : ℝ) : (R p).IsSymm := by
  ext i j
  change f p j * f p i - (if j = i ∧ j ≠ 0 then 3 else 0) =
    f p i * f p j - (if i = j ∧ i ≠ 0 then 3 else 0)
  by_cases h : i = j
  · rw [h]
  · simp [h, Ne.symm h, mul_comm]

lemma sign (p : ℝ) (x : Fin 4 → ℝ) (hx : ∑ i, x i = 0) :
    dotProduct x ((R p).mulVec x) ≤ 0 := by
  have he : x 0 = -x 1 - x 2 - x 3 := by
    simp only [Fin.sum_univ_succ] at hx
    norm_num at hx
    linarith
  have hs : dotProduct x ((R p).mulVec x) =
      -((x 1 - x 2)^2 + (x 2 - x 3)^2 + (x 3 - x 1)^2) := by
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, R, f, he]
    ring
  rw [hs]
  exact neg_nonpos.mpr (by positivity)

def law (p : ℝ) (a : Fin 3) (i : Fin 4) :=
  (if i = 0 then 1-p else 0) + (if i = a.succ then p else 0)

lemma law_sum (p : ℝ) (a : Fin 3) (F : Fin 4 → ℝ) :
    ∑ i, law p a i * F i = (1-p) * F 0 + p * F a.succ := by
  simp [law, add_mul, Finset.sum_add_distrib, ite_mul]

lemma law_one (p : ℝ) (a : Fin 3) : ∑ i, law p a i = 1 := by
  simp [law, Finset.sum_add_distrib]

lemma centered (p : ℝ) {a b : Fin 3} (hab : a ≠ b) (j : Fin 4) (hj : law p b j ≠ 0) :
    ∑ i, law p a i * R p i j = 0 := by
  have hj' : j = 0 ∨ j = b.succ := by
    by_contra! hn
    exact hj (by simp [law, hn.1, hn.2])
  rw [law_sum p a (fun i => R p i j)]
  rcases hj' with rfl | rfl <;> simp [R, f, hab] <;> ring

lemma moment (p : ℝ) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    tri (R p) (law p a) (law p b) (law p c) = (p * (1-p))^3 := by
  trans ∑ i, law p a i * ∑ j, law p b j * ∑ k, law p c k * (R p i j * R p j k * R p k i)
  · simp only [tri, Finset.mul_sum, mul_assoc]
  simp_rw [law_sum]
  simp [R, f, hab, hbc, hca]
  ring

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma positive (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (c : V → Fin 3)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (ht : HasTriangle G) :
    0 < triangleSum G (R p) (fun v => law p (c v)) := by
  classical
  obtain ⟨a,b,d,hab,hbd,hda⟩ := ht
  let T := fun u v w =>
    if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then
      tri (R p) (law p (c u)) (law p (c v)) (law p (c w)) else 0
  have hpos {u v w} (hu : G.Adj u v) (hv : G.Adj v w) (hw : G.Adj w u) : 0 < T u v w := by
    unfold T
    rw [ite_eq_left ⟨hu,hv,hw⟩, moment p (hc u v hu) (hc v w hv) (hc w u hw)]
    exact pow_pos (mul_pos hp (sub_pos.mpr hp1)) _
  have hnn (u v w : V) : 0 ≤ T u v w := by
    by_cases h : G.Adj u v ∧ G.Adj v w ∧ G.Adj w u
    · exact (hpos h.1 h.2.1 h.2.2).le
    · exact le_of_eq (ite_eq_right h).symm
  change 0 < ∑ u, ∑ v, ∑ w, T u v w
  refine Finset.sum_pos' (fun u _ => Finset.sum_nonneg fun v _ =>
    Finset.sum_nonneg fun w _ => hnn u v w) ⟨a, Finset.mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun v _ => Finset.sum_nonneg fun w _ => hnn a v w)
    ⟨b, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun w _ => hnn a b w) ⟨d, Finset.mem_univ _, hpos hab hbd hda⟩

/-- Proposition 5.2, including the two independent tolerances and rational data. -/
theorem counterexample (G : SimpleGraph V) (hc : ThreeColourable G) (ht : HasTriangle G)
    {ε τ : ℝ} (he : 0 < ε) (htau : 0 < τ) :
    Counterexample G 4 ε τ True := by
  obtain ⟨c, hcol⟩ := hc
  have htv : ∀ᶠ t : ℝ in 𝓝 0, t < 1 ∧ ∀ v w, TV (law t (c v)) (law t (c w)) < τ := by
    refine Eventually.and (gt_mem_nhds one_pos) ?_
    refine eventually_all.mpr fun v => eventually_all.mpr fun w => ?_
    have hcont (a : V) (i : Fin 4) : ContinuousAt (fun t => law t (c a) i) 0 := by
      unfold law
      split_ifs <;> fun_prop
    exact (Perturb.tv_cont (L := fun t a => law t (c a)) hcont v w).eventually
      (gt_mem_nhds (by simpa [TV, law] using htau))
  obtain ⟨p,hp,hr,hp1,htv'⟩ := small (htv.filter_mono nhdsWithin_le_nhds)
  refine Perturb.construction violation (by decide) G (R p) (sym p) (sign p)
    (fun v => law p (c v)) ?_ (fun v => law_one p (c v))
    (fun u v h => centered p (hcol u v h)) (positive p hp hp1 c hcol ht) he htv' True ?_
  · intro v i
    unfold law
    split_ifs <;> linarith
  · intro _
    have fr (i : Fin 4) : RationalEntry (f p i) := by
      unfold f
      split
      · simpa only [zero_sub] using zero.sub hr
      · exact one.sub hr
    constructor
    · intro i j
      refine ((fr i).mul (fr j)).sub ?_
      split
      · simpa using nat 3
      · exact zero
    · intro v i
      unfold law
      exact add (by split <;> [exact one.sub hr; exact zero]) (by split <;> [exact hr; exact zero])

end PottsFields.PottsLocalFields.Four
