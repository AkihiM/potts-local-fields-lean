module

public import PottsFields.PottsLocalFields

@[expose] public noncomputable section
open scoped Matrix BigOperators Topology
open Filter
namespace PottsFields.PottsLocalFields

/- Generalization of the spectral argument of P2, DoubleCovers.Basic. -/
private lemma quad_eq_sum_eigen {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (hH : W.IsHermitian)
    (x : Fin q → ℝ) :
    dotProduct x (W.mulVec x) =
      ∑ i : Fin q, hH.eigenvalues i * ((hH.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp i) ^ 2 := by
  let ev := hH.eigenvalues
  let b := hH.eigenvectorBasis
  let c : Fin q → ℝ := fun i => (b.repr (WithLp.toLp 2 x)).ofLp i
  have hx : x = ∑ i : Fin q, c i • (b i).ofLp := by
    have h := (b.sum_repr' (WithLp.toLp 2 x)).symm
    have h2 := congrArg WithLp.ofLp h
    simp only [c, b.repr_apply_apply]
    simpa [WithLp.ofLp_sum] using h2
  have hWx : W.mulVec x = ∑ i : Fin q, (ev i * c i) • (b i).ofLp := by
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  conv_lhs => rw [hWx, hx]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · rw [smul_dotProduct, dotProduct_smul]
    have hon : dotProduct (b i).ofLp (b i).ofLp = 1 := by
      have hsq : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, sq] using hsq
    simp [hon, c, ev, sq]; ring
  · intro j _ hji
    rw [smul_dotProduct, dotProduct_smul]
    have horth : dotProduct (b i).ofLp (b j).ofLp = 0 := by
      have := b.orthonormal.2 (Ne.symm hji)
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using this
    simp [horth]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma signature_of_form {q : ℕ} (hq : 0 < q)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (v : Fin q → ℝ) (hv : 0 < dotProduct v (W.mulVec v))
    (U : Submodule ℝ (Fin q → ℝ)) (hdim : Module.finrank ℝ U = q - 1)
    (hU : ∀ u ∈ U, u ≠ 0 → dotProduct u (W.mulVec u) < 0) :
    Signature W hW := by
  let hH := LoopGraph.isHermitian_of_isSymm hW
  let ev := hH.eigenvalues
  let b := hH.eigenvectorBasis
  have hquad := quad_eq_sum_eigen W hH
  -- At least one positive eigenvalue
  have hpos_ge : 1 ≤ Fintype.card {i : Fin q // 0 < ev i} := by
    by_contra h
    push Not at h
    have hall : ∀ i : Fin q, ev i ≤ 0 := by
      intro i
      by_contra hi
      push Not at hi
      have hcard : 1 ≤ Fintype.card {i : Fin q // 0 < ev i} :=
        Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
      omega
    have hle : dotProduct v (W.mulVec v) ≤ 0 := by
      rw [hquad]
      exact Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonpos_of_nonneg (hall i) (sq_nonneg _)
    linarith
  -- At least q - 1 negative eigenvalues: otherwise `U` intersects span of nonneg eigenvectors nontrivially
  have hneg_ge : q - 1 ≤ Fintype.card {i : Fin q // ev i < 0} := by
    by_contra h
    push Not at h
    let Snonneg : Finset (Fin q) := Finset.univ.filter fun i => 0 ≤ ev i
    have hScard : 2 ≤ Snonneg.card := by
      have hsum : (Finset.univ.filter fun i : Fin q => ev i < 0).card + Snonneg.card = q := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i : Fin q => ev i < 0)
        simpa [Snonneg, not_lt] using this
      have hneg_eq : (Finset.univ.filter fun i : Fin q => ev i < 0).card =
          Fintype.card {i : Fin q // ev i < 0} := (Fintype.card_subtype _).symm
      omega
    let Vpos : Submodule ℝ (Fin q → ℝ) :=
      Submodule.span ℝ ((Snonneg.image fun i => (b i).ofLp) : Set (Fin q → ℝ))
    have hVdim : Module.finrank ℝ Vpos = Snonneg.card := by
      have hli : LinearIndependent ℝ (fun i : Snonneg => (b i.1).ofLp) := by
        have hli0 : LinearIndependent ℝ (fun i : Fin q => (b i).ofLp) :=
          b.toBasis.linearIndependent.map'
            (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toLinearMap
            (LinearEquiv.ker _)
        exact hli0.comp Subtype.val Subtype.val_injective
      have hrange : Set.range (fun i : Snonneg => (b i.1).ofLp) =
          ((Snonneg.image fun i => (b i).ofLp) : Set (Fin q → ℝ)) := by
        ext x; simp
      rw [show Vpos = Submodule.span ℝ (Set.range (fun i : Snonneg => (b i.1).ofLp))
        by rw [hrange]]
      rw [finrank_span_eq_card hli, Fintype.card_coe]
    have hinf_pos : 0 < Module.finrank ℝ (U ⊓ Vpos : Submodule ℝ (Fin q → ℝ)) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U Vpos
      have h2 : Module.finrank ℝ (U ⊔ Vpos : Submodule ℝ (Fin q → ℝ)) ≤ q := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U ⊔ Vpos)
      omega
    have hne : ∃ u ∈ U ⊓ Vpos, u ≠ 0 := by
      by_contra hall
      push Not at hall
      have hbot : (U ⊓ Vpos : Submodule ℝ (Fin q → ℝ)) = ⊥ :=
        (Submodule.eq_bot_iff _).mpr hall
      rw [hbot, finrank_bot] at hinf_pos
      omega
    obtain ⟨u, ⟨huU, huV⟩, hu0⟩ := hne
    have hneg_u : dotProduct u (W.mulVec u) < 0 := hU u huU hu0
    have hnonneg_u : 0 ≤ dotProduct u (W.mulVec u) := by
      rw [hquad]
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases hi : 0 ≤ ev i
      · exact mul_nonneg hi (sq_nonneg _)
      · have hzero : (b.repr (WithLp.toLp 2 u)).ofLp i = 0 := by
          have : ∀ w ∈ Vpos, (b.repr (WithLp.toLp 2 w)).ofLp i = 0 := by
            intro w hw
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
            · intro y hy
              simp only [Finset.mem_coe, Finset.mem_image] at hy
              obtain ⟨j, hj, rfl⟩ := hy
              have hji : j ≠ i := by
                intro heq; subst heq
                simp only [Snonneg, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact hi hj
              have : (b.repr (b j)).ofLp i = 0 := by
                simp [Ne.symm hji]
              simpa using this
            · simp
            · intro x y _ _ hx hy; simp [hx, hy]
            · intro c x _ hx; simp [hx]
          exact this u huV
        change 0 ≤ hH.eigenvalues i * ((b.repr (WithLp.toLp 2 u)).ofLp i) ^ 2
        rw [hzero]; simp
    linarith
  -- Total cardinality is q, so both inequalities are equalities
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin q => 0 < ev i)
      (Finset.univ.filter fun i : Fin q => ev i < 0) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    linarith
  have htot : Fintype.card {i : Fin q // 0 < ev i} + Fintype.card {i : Fin q // ev i < 0} ≤ q := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ ((Finset.univ.filter fun i : Fin q => 0 < ev i) ∪ (Finset.univ.filter fun i : Fin q => ev i < 0))
  change Fintype.card {i : Fin q // 0 < ev i} = 1 ∧ Fintype.card {i : Fin q // ev i < 0} = q - 1
  omega

lemma signature_of_zeroSum {q : ℕ} (hq : 0 < q)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (hp : ∀ i j, 0 < W i j)
    (hn : ∀ x : Fin q → ℝ, ∑ i, x i = 0 → x ≠ 0 → dotProduct x (W.mulVec x) < 0) :
    Signature W hW := by
  let k : Fin q := ⟨0,hq⟩
  let f : (Fin q → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, x i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  have hs : Function.Surjective f := by
    intro r
    refine ⟨fun i => if i = k then r else 0, ?_⟩
    change ∑ i : Fin q, (if i = k then r else (0 : ℝ)) = r
    simp
  refine signature_of_form hq W hW (fun _ => 1) ?_ (LinearMap.ker f) ?_ (fun x hx => hn x hx)
  · let : Nonempty (Fin q) := ⟨k⟩
    exact Finset.sum_pos (fun i _ => mul_pos one_pos
      (Finset.sum_pos (fun j _ => mul_pos (hp i j) one_pos) Finset.univ_nonempty)) Finset.univ_nonempty
  · have he := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at he
    omega

namespace Perturb
variable {q : ℕ}

def avg (R : Matrix (Fin q) (Fin q) ℝ) (i : Fin q) := (∑ j, R i j) / (q : ℝ)
def shift (R : Matrix (Fin q) (Fin q) ℝ) (i j : Fin q) := R i j - avg R i - avg R j
def kernel (R : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j => 1 + t * shift R i j - t ^ 2 * (if i = j then 1 else 0)

lemma symm (R : Matrix (Fin q) (Fin q) ℝ) (h : R.IsSymm) (t : ℝ) : (kernel R t).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, kernel, shift]
  rw [h.apply i j]
  simp only [eq_comm (a := j) (b := i)]
  ring

lemma rows (hq : 0 < q) (R : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) (i j : Fin q) :
    ∑ k, kernel R t i k = ∑ k, kernel R t j k := by
  have h (u : Fin q) : (q : ℝ) * avg R u = ∑ k, R u k := by
    unfold avg
    field_simp
  simp only [kernel, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    shift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
  simp

lemma form (R : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) (x : Fin q → ℝ) (hx : ∑ i, x i = 0) :
    dotProduct x ((kernel R t).mulVec x) =
    t * dotProduct x (R.mulVec x) - t^2 * ∑ i, x i ^ 2 := by
  have h (i : Fin q) : ((kernel R t).mulVec x) i =
      t * (R.mulVec x i - ∑ j, avg R j * x j) - t ^ 2 * x i := by
    simp only [Matrix.mulVec, dotProduct, kernel, shift, sub_mul, add_mul, one_mul,
      mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx, mul_zero, sub_zero, zero_add, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  unfold dotProduct
  simp_rw [h, mul_sub, mul_left_comm (x _) t, mul_left_comm (x _) (t^2),
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hx, zero_mul]
  simp [sq]

lemma inertia (hq : 0 < q) (R : Matrix (Fin q) (Fin q) ℝ) (h : R.IsSymm)
    (hn : ∀ x : Fin q → ℝ, ∑ i, x i = 0 → dotProduct x (R.mulVec x) ≤ 0)
    {t : ℝ} (ht : 0 < t) (hp : ∀ i j, 0 < kernel R t i j) :
    Signature (kernel R t) (symm R h t) := by
  refine signature_of_zeroSum hq _ _ hp fun x hx hne => ?_
  rw [form R t x hx]
  have hh : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  exact sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ht.le (hn x hx))
    (mul_pos (sq_pos_of_pos ht) hh))

end Perturb
end PottsFields.PottsLocalFields
