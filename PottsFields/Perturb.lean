module

public import PottsFields.Normalize

@[expose] public noncomputable section
open scoped Matrix BigOperators Topology
open Filter
namespace PottsFields.PottsLocalFields.Perturb

open RationalEntry Expansion
universe u
variable {q : ℕ} {V : Type u} [Fintype V]

/-- Moving inside the simplex while preserving a strict inequality. -/
lemma interior (hq : 0 < q) (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (L : V → Fin q → ℝ)
    (hl : ∀ v i, 0 ≤ L v i) (hs : ∀ v, ∑ i, L v i = 1)
    {ε τ : ℝ} (hw : ∀ i j, 0 < W i j) (he : ∀ i j, |W i j - 1| < ε)
    (hr : ∀ i j, ∑ k, W i k = ∑ k, W j k) (hi : Signature W hW)
    (ht : ∀ v w, TV (L v) (L w) < τ)
    (hv : boundB G W hW L < partFunLoc G W hW L)
    (P : Prop) (hP : P → (∀ i j, RationalEntry (W i j)) ∧ (∀ v i, RationalEntry (L v i))) :
    Counterexample G q ε τ P := by
  let M (s : ℝ) (v : V) (i : Fin q) := (1 - s) * L v i + s / q
  have hM : M 0 = L := by ext; simp [M]
  have hc (v : V) (i : Fin q) : ContinuousAt (fun s => M s v i) 0 := by unfold M; fun_prop
  have good : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 ∧
      boundB G W hW (M s) < partFunLoc G W hW (M s) ∧ ∀ v w, TV (M s v) (M s w) < τ := by
    refine Eventually.and (gt_mem_nhds one_pos) (Eventually.and ?_ ?_)
    · exact (continuous_bound G W hW M hc).eventually_lt (continuous_loc G W hW M hc)
        (by simpa [hM] using hv)
    · exact eventually_all.mpr fun v => eventually_all.mpr fun w =>
        (tv_cont hc v w).eventually (gt_mem_nhds (by simpa [hM] using ht v w))
  obtain ⟨s, sp, sr, sl, sv, st⟩ := small (good.filter_mono nhdsWithin_le_nhds)
  refine ⟨W, hW, M s, ⟨hw,he,hr,hi,?_,?_,st⟩, sv, fun h => ⟨(hP h).1, ?_⟩⟩
  · exact fun v i => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr sl.le) (hl v i))
      (div_pos sp (by positivity))
  · intro v
    simp only [M, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · exact fun v i => ((one.sub sr).mul ((hP h).2 v i)).add (sr.div (nat q))

def gauge (R : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) (i : Fin q) := 1 + t * avg R i
def tilted (R : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j => gauge R t i * gauge R t j * kernel R t i j

lemma tilted_symm (R : Matrix (Fin q) (Fin q) ℝ) (h : R.IsSymm) (t : ℝ) :
    (tilted R t).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, tilted, (symm R h t).apply i j]
  ring

def correction (R : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j => avg R i * avg R j +
    (avg R i + avg R j + t * avg R i * avg R j) * shift R i j -
    gauge R t i * gauge R t j * (if i = j then 1 else 0)

lemma corrected (R : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) (i j : Fin q) :
    tilted R t i j = 1 + t * (R i j + t * correction R t i j) := by
  unfold tilted kernel correction gauge shift
  ring

/-- A centred first-order perturbation yields examples with exactly constant row sums.
The negative quadratic correction makes the signature strict. -/
lemma construction (viol : Violations.{u}) (hq : 0 < q) (G : SimpleGraph V)
    (R : Matrix (Fin q) (Fin q) ℝ) (hR : R.IsSymm)
    (hn : ∀ x : Fin q → ℝ, ∑ i, x i = 0 → dotProduct x (R.mulVec x) ≤ 0)
    (L : V → Fin q → ℝ) (hl : ∀ v i, 0 ≤ L v i) (hs : ∀ v, ∑ i, L v i = 1)
    (hc : ∀ v w, G.Adj v w → ∀ j, L w j ≠ 0 → ∑ i, L v i * R i j = 0)
    (ht : 0 < triangleSum G R L)
    {ε τ : ℝ} (he : 0 < ε) (htv : ∀ v w, TV (L v) (L w) < τ)
    (P : Prop) (hP : P → (∀ i j, RationalEntry (R i j)) ∧ (∀ v i, RationalEntry (L v i))) :
    Counterexample G q ε τ P := by
  classical
  have hv := viol G L (tilted R) (tilted_symm R hR) R hR (correction R)
    (by intros; unfold correction gauge; fun_prop) (Eventually.of_forall (corrected R)) hs hc ht
  let M (t : ℝ) (v : V) (i : Fin q) := gauge R t i ^ G.degree v * L v i
  have M0 : M 0 = L := by ext; simp [M,gauge]
  have cm (v : V) (i : Fin q) : ContinuousAt (fun t => M t v i) 0 := by unfold M gauge; fun_prop
  have cs (v : V) : ContinuousAt (fun t => ∑ i, M t v i) 0 :=
    tendsto_finsetSum _ fun i _ => (cm v i).tendsto
  have cs0 (v : V) : ∑ i, M 0 v i = 1 := by rw [M0, hs]
  have cn (v : V) (i : Fin q) : ContinuousAt (fun t => normField (M t) v i) 0 :=
    (cm v i).div (cs v) (by simp [cs0])
  have n0 : normField (M 0) = L := by ext; simp [normField,M0,hs]
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ i j, 0 < kernel R t i j ∧ |kernel R t i j - 1| < ε) ∧
      (∀ i, 0 < gauge R t i) ∧ (∀ v, 0 < ∑ i, M t v i) ∧
      ∀ v w, TV (normField (M t) v) (normField (M t) w) < τ := by
    refine Eventually.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
      (Eventually.and (eventually_all.mpr fun i => ?_)
        (Eventually.and (eventually_all.mpr fun v => ?_)
          (eventually_all.mpr fun v => eventually_all.mpr fun w => ?_)))
    · have ck : ContinuousAt (fun t => kernel R t i j) 0 := by unfold kernel; fun_prop
      exact (ck.eventually (lt_mem_nhds (by simp [kernel]))).and
        ((ck.sub continuousAt_const).abs.eventually (gt_mem_nhds (by simpa [kernel] using he)))
    · have cg : ContinuousAt (fun t => gauge R t i) 0 := by unfold gauge; fun_prop
      exact cg.eventually (lt_mem_nhds (by simp [gauge]))
    · exact (cs v).eventually (lt_mem_nhds (by simp [cs0]))
    · exact (tv_cont (L := fun t => normField (M t)) cn v w).eventually
        (gt_mem_nhds (by simpa [n0] using htv v w))
  obtain ⟨t,tp,tr,tv,tw,tg,ts,td⟩ := small (hv.and (hg.filter_mono nhdsWithin_le_nhds))
  rw [boundB_scale_diag G (kernel R t) (tilted R t) (symm R hR t) _ (gauge R t)
        (fun _ _ => rfl),
      partFunLoc_scale_diag G (kernel R t) (tilted R t) (symm R hR t) _ (gauge R t)
        (fun _ _ => rfl)] at tv
  have wp (i j : Fin q) := (tw i j).1
  have mp (v : V) (i : Fin q) : 0 ≤ M t v i := mul_nonneg (pow_nonneg (tg i).le _) (hl v i)
  refine interior hq G (kernel R t) (symm R hR t) (normField (M t))
    (fun v i => div_nonneg (mp v i) (ts v).le) (fun v => norm_sum _ (ts v)) wp
    (fun i j => (tw i j).2) (rows hq R t) (inertia hq R hR hn tp wp) td
    (transfer G _ _ wp (M t) mp ts tv) P ?_
  intro h
  have mr (v : V) (i : Fin q) : RationalEntry (M t v i) :=
    ((one.add (tr.mul ((sum ((hP h).1 i)).div (nat q)))).pow _).mul ((hP h).2 v i)
  exact ⟨rational_kernel R (hP h).1 t tr, fun v i => (mr v i).div (sum (mr v))⟩

end PottsFields.PottsLocalFields.Perturb
