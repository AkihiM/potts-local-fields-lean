module

public import PottsFields.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reverse Sidorenko inequality for the antiferromagnetic Potts model with local fields

Self-contained Lean 4 formalization of Theorem 1.1 of X. Huang,
*A reverse Sidorenko inequality for the antiferromagnetic Potts model with local fields*,
Zenodo (2026), DOI 10.5281/zenodo.25163210, adapted from DoubleCovers (P2) with public analytic lemmas and a joint
induction for the triangle-free case.
-/

@[expose] public noncomputable section

namespace PottsFields

open scoped Matrix BigOperators

namespace PottsLocalFields

lemma Zst_nonneg {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (s t : ℕ) (B C : Fin q → ℝ)
    (hWn : ∀ i j, 0 ≤ W i j) (hBn : ∀ i, 0 ≤ B i) (hCn : ∀ i, 0 ≤ C i) :
    0 ≤ Zst W s t B C := by
  unfold Zst
  refine Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun a _ => hBn (x a)) ?_
  exact pow_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hCn j) (Finset.prod_nonneg fun a _ => hWn (x a) j)) t

lemma Zst_pos {q : ℕ} (hq : 0 < q) (W : Matrix (Fin q) (Fin q) ℝ) (s t : ℕ) (B C : Fin q → ℝ)
    (hWp : ∀ i j, 0 < W i j) (hBp : ∀ i, 0 < B i) (hCp : ∀ i, 0 < C i) :
    0 < Zst W s t B C := by
  unfold Zst
  have : Nonempty (Fin s → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  refine Finset.sum_pos (fun x _ => mul_pos (Finset.prod_pos fun a _ => hBp (x a)) ?_)
    Finset.univ_nonempty
  exact pow_pos (Finset.sum_pos (fun j _ =>
    mul_pos (hCp j) (Finset.prod_pos fun a _ => hWp (x a) j)) Finset.univ_nonempty) t

lemma Zst_eq_partFunP_Kdd {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (d : ℕ) (p : Fin q → ℝ) :
    Zst W d d p p = partFunP (completeBipartite d) W hW p := by
  classical
  rw [Zst_eq_double_sum]
  unfold partFunP
  have hre : (∑ σ : Fin d ⊕ Fin d → Fin q, (∏ v, p (σ v)) *
        ∏ e ∈ (completeBipartite d).edgeFinset, edgeWeight W hW σ e) =
      ∑ x : Fin d → Fin q, ∑ y : Fin d → Fin q,
        (∏ v, p ((Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) (Fin q)).symm (x, y) v)) *
        ∏ e ∈ (completeBipartite d).edgeFinset, edgeWeight W hW
          ((Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) (Fin q)).symm (x, y)) e :=
    (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) (Fin q)).symm _ _ fun _ => rfl).symm.trans
      (Fintype.sum_prod_type _)
  refine (?_ : _ = ∑ x : Fin d → Fin q, ∑ y : Fin d → Fin q,
      (∏ v, p ((Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) (Fin q)).symm (x, y) v)) *
      ∏ e ∈ (completeBipartite d).edgeFinset, edgeWeight W hW
        ((Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) (Fin q)).symm (x, y)) e).trans
    (hre.symm.trans (Finset.sum_congr (by ext σ; simp) fun σ _ =>
      congrArg _ (Finset.prod_congr (by ext e; simp) fun _ _ => rfl)))
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  set σ : Fin d ⊕ Fin d → Fin q :=
    (Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) (Fin q)).symm (x, y)
  have hv : (∏ v : Fin d ⊕ Fin d, p (σ v)) =
      (∏ a : Fin d, p (x a)) * (∏ b : Fin d, p (y b)) := by
    rw [Fintype.prod_sum_type]; rfl
  have he : (∏ e ∈ (completeBipartite d).edgeFinset, edgeWeight W hW σ e) =
      ∏ a : Fin d, ∏ b : Fin d, W (x a) (y b) := by
    rw [← Fintype.prod_prod_type']
    symm
    refine Finset.prod_bij (fun ab _ => s(Sum.inl ab.1, Sum.inr ab.2)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ _
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp [completeBipartite]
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
          | inl _ => simp [completeBipartite] at he
          | inr b => exact ⟨(a, b), Finset.mem_univ _, rfl⟩
        | inr b => cases v with
          | inl a => exact ⟨(a, b), Finset.mem_univ _, Sym2.eq_swap⟩
          | inr _ => simp [completeBipartite] at he
    · intro ⟨a, b⟩ _; rfl
  rw [hv, he]

/-! ### Generalized Hölder inequality for finite sums -/

lemma weighted_holder {ι κ : Type*} [Fintype ι] (S : Finset κ)
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i)
    (R : κ → ι → ℝ) (hR : ∀ j ∈ S, ∀ i, 0 ≤ R j i)
    (η : κ → ℝ) (hη : ∀ j ∈ S, 0 ≤ η j) (hsum : ∑ j ∈ S, η j = 1) :
    ∑ i : ι, A i * ∏ j ∈ S, R j i ^ η j ≤
    ∏ j ∈ S, (∑ i : ι, A i * R j i) ^ η j := by
  classical
  by_cases hzero : ∃ j ∈ S, ∑ i : ι, A i * R j i = 0
  · obtain ⟨j0, hj0, hSj0⟩ := hzero
    by_cases hη0 : η j0 = 0
    · have hsub : ∑ j ∈ S.erase j0, η j = 1 := by
        rw [Finset.sum_erase_eq_sub hj0, hη0, sub_zero, hsum]
      have hL : ∀ i : ι, ∏ j ∈ S, R j i ^ η j = ∏ j ∈ S.erase j0, R j i ^ η j := fun i => by
        rw [← Finset.mul_prod_erase S _ hj0, hη0, Real.rpow_zero, one_mul]
      have hR_eq : ∏ j ∈ S, (∑ i, A i * R j i) ^ η j =
          ∏ j ∈ S.erase j0, (∑ i, A i * R j i) ^ η j := by
        rw [← Finset.mul_prod_erase S _ hj0, hη0, Real.rpow_zero, one_mul]
      simp_rw [hL]
      rw [hR_eq]
      exact weighted_holder (S.erase j0) A hA R
        (fun j hj => hR j (Finset.mem_of_mem_erase hj)) η
        (fun j hj => hη j (Finset.mem_of_mem_erase hj)) hsub
    · have hηpos : 0 < η j0 := lt_of_le_of_ne (hη j0 hj0) (Ne.symm hη0)
      have hall0 : ∀ i : ι, A i * R j0 i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hA i) (hR j0 hj0 i)).mp hSj0 i (Finset.mem_univ i)
      have hL0 : ∑ i : ι, A i * ∏ j ∈ S, R j i ^ η j = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases mul_eq_zero.mp (hall0 i) with hAi | hRi
        · simp [hAi]
        · have : ∏ j ∈ S, R j i ^ η j = 0 :=
            Finset.prod_eq_zero hj0 (by rw [hRi, Real.zero_rpow hηpos.ne'])
          simp [this]
      rw [hL0]
      exact Finset.prod_nonneg fun j hj => Real.rpow_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (hA i) (hR j hj i)) _
  · push Not at hzero
    have hPpos : ∀ j ∈ S, 0 < ∑ i : ι, A i * R j i := fun j hj =>
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_nonneg (hA i) (hR j hj i)) (Ne.symm (hzero j hj))
    let M : ℝ := ∏ j ∈ S, (∑ i : ι, A i * R j i) ^ η j
    have hMpos : 0 < M := Finset.prod_pos fun j hj => Real.rpow_pos_of_pos (hPpos j hj) _
    suffices h : (∑ i : ι, A i * ∏ j ∈ S, R j i ^ η j) / M ≤ 1 by
      exact (div_le_one hMpos).mp h
    calc (∑ i : ι, A i * ∏ j ∈ S, R j i ^ η j) / M
        = ∑ i : ι, A i * ∏ j ∈ S, (R j i / ∑ k : ι, A k * R j k) ^ η j := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_div_assoc]
          congr 1
          dsimp [M]
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Real.div_rpow (hR j hj i) (hPpos j hj).le]
      _ ≤ ∑ i : ι, A i * ∑ j ∈ S, η j * (R j i / ∑ k : ι, A k * R j k) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hA i)
          exact Real.geom_mean_le_arith_mean_weighted S η
            (fun j => R j i / ∑ k : ι, A k * R j k) hη hsum
            (fun j hj => div_nonneg (hR j hj i) (hPpos j hj).le)
      _ = ∑ j ∈ S, η j * ((∑ i : ι, A i * R j i) / (∑ k : ι, A k * R j k)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc ∑ i : ι, A i * (η j * (R j i / ∑ k : ι, A k * R j k))
              = η j * ((∑ i : ι, A i * R j i) / (∑ k : ι, A k * R j k)) := by
                rw [Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = _ := by ring
      _ = ∑ j ∈ S, η j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [div_self (hPpos j hj).ne', mul_one]
      _ = 1 := hsum
termination_by S.card
decreasing_by convert Finset.card_erase_lt_of_mem hj0

/-! ### Lemma 2.1 of Huang 2026: one updated endpoint -/

lemma log_convex_step {L : ℕ → ℝ} {h : ℕ} (hnn : ∀ r ≤ h, 0 ≤ L r)
    (hlc : ∀ r, r + 2 ≤ h → L (r + 1) ^ 2 ≤ L r * L (r + 2)) :
    ∀ k, 1 ≤ k → k ≤ h → L 1 ^ k ≤ L 0 ^ (k - 1) * L k := by
  have hback : ∀ r, r + 1 ≤ h → L r ^ (r + 1) ≤ L 0 * L (r + 1) ^ r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      have hstep := hlc r (by omega)
      by_cases hL : L (r + 1) = 0
      · simp [hL]
        exact mul_nonneg (hnn 0 (by omega)) (pow_nonneg (hnn (r + 2) hr) _)
      · have hLpos : 0 < L (r + 1) := lt_of_le_of_ne (hnn (r + 1) (by omega)) (Ne.symm hL)
        have h1 : L (r + 1) ^ (2 * (r + 1)) ≤ L r ^ (r + 1) * L (r + 2) ^ (r + 1) := by
          rw [pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (sq_nonneg _) hstep (r + 1)
        have h2 : L r ^ (r + 1) * L (r + 2) ^ (r + 1) ≤
            (L 0 * L (r + 1) ^ r) * L (r + 2) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right ih' (pow_nonneg (hnn (r + 2) hr) _)
        have h3 : L (r + 1) ^ (r + 2) * L (r + 1) ^ r ≤
            (L 0 * L (r + 2) ^ (r + 1)) * L (r + 1) ^ r := by
          have hl : L (r + 1) ^ (r + 2) * L (r + 1) ^ r = L (r + 1) ^ (2 * (r + 1)) := by
            rw [← pow_add]; congr 1; omega
          linarith
        exact le_of_mul_le_mul_right h3 (pow_pos hLpos r)
  intro k hk hkh
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have ih' := ih (by omega) (by omega)
      have hb := hback m hkh
      have h1 : L 1 ^ (m * (m + 1)) ≤ (L 0 ^ (m - 1) * L m) ^ (m + 1) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg (hnn 1 (by omega)) m) ih' (m + 1)
      have h2 : (L 0 ^ (m - 1) * L m) ^ (m + 1) ≤ L 0 ^ (m * m) * L (m + 1) ^ m := by
        rw [mul_pow, ← pow_mul]
        calc L 0 ^ ((m - 1) * (m + 1)) * L m ^ (m + 1)
            ≤ L 0 ^ ((m - 1) * (m + 1)) * (L 0 * L (m + 1) ^ m) :=
              mul_le_mul_of_nonneg_left hb (pow_nonneg (hnn 0 (by omega)) _)
          _ = L 0 ^ ((m - 1) * (m + 1) + 1) * L (m + 1) ^ m := by rw [pow_succ]; ring
          _ = L 0 ^ (m * m) * L (m + 1) ^ m := by
              congr 2; zify [show 1 ≤ m by omega]; ring
      have htot : (L 1 ^ (m + 1)) ^ m ≤ (L 0 ^ m * L (m + 1)) ^ m := by
        rw [← pow_mul, mul_pow, ← pow_mul, mul_comm (m + 1) m]
        exact h1.trans h2
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt
        (mul_nonneg (pow_nonneg (hnn 0 (by omega)) m) (hnn (m + 1) hkh)) (by omega : m ≠ 0)
      simp only [Nat.add_sub_cancel] at this
      linarith

lemma gram_holder_step {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i)
    (μ : κ → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (f : ι → κ → ℝ) (hf : ∀ i y, 0 ≤ f i y)
    (g : κ → ℝ) (hg : ∀ y, 0 ≤ g y)
    {p : ℝ} (hp : 1 ≤ p) :
    ∑ i : ι, A i * (∑ y : κ, μ y * f i y * g y) ^ p ≤
    (∑ y : κ, μ y * g y ^ 2) ^ (p / 2) *
    (∑ i : ι, ∑ j : ι, A i * A j * (∑ y : κ, μ y * f i y * f j y) ^ p) ^ ((1 : ℝ) / 2) := by
  let u : ι → ℝ := fun i => ∑ y : κ, μ y * f i y * g y
  let T : ι → ι → ℝ := fun i j => ∑ y : κ, μ y * f i y * f j y
  let G0 : ℝ := ∑ y : κ, μ y * g y ^ 2
  have hu_nn : ∀ i, 0 ≤ u i := fun i => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hμ y) (hf i y)) (hg y)
  have hT_nn : ∀ i j, 0 ≤ T i j := fun i j => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hμ y) (hf i y)) (hf j y)
  have hG0_nn : 0 ≤ G0 := Finset.sum_nonneg fun y _ => mul_nonneg (hμ y) (sq_nonneg _)
  let S : ℝ := ∑ i : ι, A i * u i ^ p
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hA i) (Real.rpow_nonneg (hu_nn i) p)
  by_cases hS0 : S = 0
  · rw [show ∑ i : ι, A i * (∑ y : κ, μ y * f i y * g y) ^ p = S from rfl, hS0]
    exact mul_nonneg (Real.rpow_nonneg hG0_nn _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hA i) (hA j)) (Real.rpow_nonneg (hT_nn i j) p)) _)
  have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  have hCS : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) →
      (∑ i : ι, A i * v i * u i) ^ 2 ≤
      G0 * ∑ i : ι, ∑ j : ι, A i * A j * (v i * v j) * T i j := by
    intro v hv
    have hlhs : ∑ i : ι, A i * v i * u i =
        ∑ y : κ, (Real.sqrt (μ y) * g y) * (Real.sqrt (μ y) * ∑ i : ι, A i * v i * f i y) := by
      simp_rw [u, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsq : Real.sqrt (μ y) * Real.sqrt (μ y) = μ y := Real.mul_self_sqrt (hμ y)
      refine Finset.sum_congr rfl fun i _ => ?_
      calc A i * v i * (μ y * f i y * g y)
          = (Real.sqrt (μ y) * Real.sqrt (μ y)) * g y * (A i * v i * f i y) := by rw [hsq]; ring
        _ = (Real.sqrt (μ y) * g y) * (Real.sqrt (μ y) * (A i * v i * f i y)) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : κ => Real.sqrt (μ y) * g y)
      (fun y : κ => Real.sqrt (μ y) * ∑ i : ι, A i * v i * f i y)
    rw [← hlhs] at hcs
    have h1 : (∑ y : κ, (Real.sqrt (μ y) * g y) ^ 2) = G0 :=
      Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (hμ y)]
    have h2 : (∑ y : κ, (Real.sqrt (μ y) * ∑ i : ι, A i * v i * f i y) ^ 2) =
        ∑ i : ι, ∑ j : ι, A i * A j * (v i * v j) * T i j := by
      have hexp : ∀ y : κ, (Real.sqrt (μ y) * ∑ i : ι, A i * v i * f i y) ^ 2 =
          ∑ i : ι, ∑ j : ι, A i * A j * (v i * v j) * (μ y * f i y * f j y) := fun y => by
        rw [mul_pow, Real.sq_sqrt (hμ y), sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    rw [h1, h2] at hcs
    exact hcs
  by_cases hp1 : p = 1
  · subst hp1
    have hcs := hCS (fun _ => 1) (fun _ => zero_le_one)
    simp only [mul_one, Real.rpow_one] at hcs ⊢
    have hS1 : ∑ i : ι, A i * u i = S := by simp [S]
    rw [show (∑ x : ι, A x * ∑ y : κ, μ y * f x y * g y) = S from hS1]
    have hsq : S ^ 2 ≤ (G0 ^ ((1 : ℝ) / 2) *
        (∑ i : ι, ∑ j : ι, A i * A j * T i j) ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (G0 ^ _), ← Real.rpow_mul hG0_nn,
          ← Real.rpow_natCast ((∑ i, ∑ j, A i * A j * T i j) ^ _),
          ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (hA i) (hA j)) (hT_nn i j))]
      norm_num
      rw [← hS1]
      exact hcs
    have hrhs_nn : 0 ≤ G0 ^ ((1 : ℝ) / 2) *
        (∑ i : ι, ∑ j : ι, A i * A j * T i j) ^ ((1 : ℝ) / 2) :=
      mul_nonneg (Real.rpow_nonneg hG0_nn _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (hA i) (hA j)) (hT_nn i j)) _)
    nlinarith
  · have hpgt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    let p' : ℝ := p / (p - 1)
    have hpm1 : 0 < p - 1 := by linarith
    have hp'_pos : 0 < p' := div_pos (by linarith) hpm1
    have hconj : 1 / p + 1 / p' = 1 := by dsimp [p']; field_simp; ring
    have hconj' : (p - 1) * p' = p := by dsimp [p']; field_simp
    let v : ι → ℝ := fun i => u i ^ (p - 1) / S ^ (1 / p')
    have hv_nn : ∀ i, 0 ≤ v i := fun i =>
      div_nonneg (Real.rpow_nonneg (hu_nn i) _) (Real.rpow_nonneg hSpos.le _)
    have hv_norm : ∑ i : ι, A i * v i ^ p' = 1 := by
      have hterm : ∀ i : ι, A i * v i ^ p' = A i * u i ^ p / S := fun i => by
        dsimp [v]
        rw [Real.div_rpow (Real.rpow_nonneg (hu_nn i) _) (Real.rpow_nonneg hSpos.le _),
            ← Real.rpow_mul (hu_nn i), hconj',
            ← Real.rpow_mul hSpos.le, one_div_mul_cancel hp'_pos.ne', Real.rpow_one,
            mul_div_assoc]
      simp_rw [hterm, ← Finset.sum_div, show ∑ i : ι, A i * u i ^ p = S from rfl, div_self hSpos.ne']
    have hvu : ∑ i : ι, A i * v i * u i = S ^ (1 / p) := by
      have hterm : ∀ i : ι, A i * v i * u i = A i * u i ^ p / S ^ (1 / p') := fun i => by
        dsimp [v]
        have hu_pow : u i ^ (p - 1) * u i = u i ^ p := by
          conv_rhs => rw [show p = (p - 1) + 1 by ring]
          rw [Real.rpow_add_of_nonneg (hu_nn i) hpm1.le zero_le_one, Real.rpow_one]
        calc A i * (u i ^ (p - 1) / S ^ (1 / p')) * u i
            = A i * (u i ^ (p - 1) * u i) / S ^ (1 / p') := by ring
          _ = A i * u i ^ p / S ^ (1 / p') := by rw [hu_pow]
      simp_rw [hterm, ← Finset.sum_div, show ∑ i : ι, A i * u i ^ p = S from rfl]
      rw [div_eq_iff (Real.rpow_pos_of_pos hSpos _).ne', ← Real.rpow_add hSpos, hconj, Real.rpow_one]
    have hhold : ∑ i : ι, ∑ j : ι, A i * A j * (v i * v j) * T i j ≤
        (∑ i : ι, ∑ j : ι, A i * A j * T i j ^ p) ^ (1 / p) := by
      have h := weighted_holder (S := (Finset.univ : Finset (Fin 2)))
        (A := fun ij : ι × ι => A ij.1 * A ij.2)
        (fun ij => mul_nonneg (hA ij.1) (hA ij.2))
        (R := fun k ij => if k = 0 then v ij.1 ^ p' * v ij.2 ^ p' else T ij.1 ij.2 ^ p)
        (fun k _ ij => by
          split_ifs
          · exact mul_nonneg (Real.rpow_nonneg (hv_nn _) _) (Real.rpow_nonneg (hv_nn _) _)
          · exact Real.rpow_nonneg (hT_nn _ _) _)
        (η := fun k => if k = 0 then 1 / p' else 1 / p)
        (fun k _ => by split_ifs <;> positivity)
        (by rw [Fin.sum_univ_two]; simp; simp only [one_div] at hconj; linarith)
      simp only [Fin.prod_univ_two, Fin.isValue, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false] at h
      have hL : (∑ ij : ι × ι, A ij.1 * A ij.2 *
          ((v ij.1 ^ p' * v ij.2 ^ p') ^ (1 / p') * (T ij.1 ij.2 ^ p) ^ (1 / p))) =
          ∑ i : ι, ∑ j : ι, A i * A j * (v i * v j) * T i j := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Real.mul_rpow (Real.rpow_nonneg (hv_nn i) _) (Real.rpow_nonneg (hv_nn j) _),
            ← Real.rpow_mul (hv_nn i), ← Real.rpow_mul (hv_nn j),
            mul_one_div_cancel hp'_pos.ne', Real.rpow_one, Real.rpow_one,
            ← Real.rpow_mul (hT_nn i j), mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one]
        ring
      have hR1 : (∑ ij : ι × ι, A ij.1 * A ij.2 * (v ij.1 ^ p' * v ij.2 ^ p')) = 1 := by
        rw [Fintype.sum_prod_type]
        calc ∑ i : ι, ∑ j : ι, A i * A j * (v i ^ p' * v j ^ p')
            = (∑ i : ι, A i * v i ^ p') * (∑ j : ι, A j * v j ^ p') := by
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = 1 := by rw [hv_norm]; norm_num
      have hR2 : (∑ ij : ι × ι, A ij.1 * A ij.2 * T ij.1 ij.2 ^ p) =
          ∑ i : ι, ∑ j : ι, A i * A j * T i j ^ p := Fintype.sum_prod_type _
      rw [hL, hR1, Real.one_rpow, one_mul, hR2] at h
      exact h
    have hcs := hCS v hv_nn
    rw [hvu, ← Real.rpow_natCast (S ^ _), ← Real.rpow_mul hSpos.le] at hcs
    have hstep : S ^ (2 / p) ≤ G0 * (∑ i : ι, ∑ j : ι, A i * A j * T i j ^ p) ^ (1 / p) := by
      have hmul := mul_le_mul_of_nonneg_left hhold hG0_nn
      convert hcs.trans hmul using 2; ring
    have hsum_nn : 0 ≤ ∑ i : ι, ∑ j : ι, A i * A j * T i j ^ p :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hA i) (hA j)) (Real.rpow_nonneg (hT_nn i j) p)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hSpos.le _) hstep (show (0 : ℝ) ≤ p / 2 by linarith)
    rw [← Real.rpow_mul hSpos.le,
        show (2 / p) * (p / 2) = 1 by field_simp [show p ≠ 0 by linarith], Real.rpow_one,
        Real.mul_rpow hG0_nn (Real.rpow_nonneg hsum_nn _),
        ← Real.rpow_mul hsum_nn,
        show (1 / p) * (p / 2) = 1 / 2 by field_simp [show p ≠ 0 by linarith]] at hrpow
    exact hrpow

/-- Lemma 2.1 of Huang 2026: one updated endpoint. -/
theorem path_ineq {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j)
    {a l h : ℕ} (hl : 1 ≤ l) (hla : l ≤ a) (hh : 2 ≤ h)
    (A B C : Fin q → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i) :
    ∑ i : Fin q, A i * Zst W l (h - 1) (upd W B i) C ^ ((a : ℝ) / l) ≤
    Zst W h a A B ^ ((h : ℝ)⁻¹) *
    Zst W l h B C ^ (((a : ℝ) * (h - 1 : ℕ)) / ((l : ℝ) * h)) := by
  let p : ℝ := (a : ℝ) / l
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hp : 1 ≤ p := (one_le_div hl_pos).mpr (by exact_mod_cast hla)
  let f : Fin q → (Fin l → Fin q) → ℝ := fun i y => ∏ j : Fin l, W i (y j)
  let g : (Fin l → Fin q) → ℝ := fun y => ∑ k : Fin q, C k * f k y
  have hf_nn : ∀ i y, 0 ≤ f i y := fun i y => Finset.prod_nonneg fun j _ => hWn i (y j)
  have hg_nn : ∀ y, 0 ≤ g y := fun y => Finset.sum_nonneg fun k _ => mul_nonneg (hC k) (hf_nn k y)
  let L : ℕ → ℝ := fun r =>
    ∑ x : Fin r → Fin q, (∏ j : Fin r, A (x j)) *
      (∑ y : Fin l → Fin q, (∏ j : Fin l, B (y j)) * g y ^ (h - r) *
        ∏ j : Fin r, f (x j) y) ^ p
  have hL_nn : ∀ r ≤ h, 0 ≤ L r := fun r _ =>
    Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun j _ => hA (x j))
      (Real.rpow_nonneg (Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ => hB (y j))
          (pow_nonneg (hg_nn y) _))
          (Finset.prod_nonneg fun j _ => hf_nn (x j) y)) p)
  have hL0 : L 0 = Zst W l h B C ^ p := by
    simp only [L, Fintype.sum_unique, Fin.prod_univ_zero, one_mul,
      Nat.sub_zero, mul_one]
    congr 1; unfold Zst
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2; refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; refine Finset.prod_congr rfl fun j _ => hW.apply (y j) k
  have hL1 : L 1 = ∑ i : Fin q, A i * Zst W l (h - 1) (upd W B i) C ^ p := by
    dsimp [L]
    let e : Fin q ≃ (Fin 1 → Fin q) := (Equiv.funUnique (Fin 1) (Fin q)).symm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e, Fin.prod_univ_one]
    have he0 : e i 0 = i := rfl
    change A (e i 0) * _ = _
    rw [he0]
    congr 2; unfold Zst upd
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib]
    dsimp only [f, g]
    have hg_eq : (∑ k : Fin q, C k * ∏ j : Fin l, W k (y j)) = ∑ j : Fin q, C j * ∏ a : Fin l, W (y a) j :=
      Finset.sum_congr rfl fun k _ => by congr 1; exact Finset.prod_congr rfl fun j _ => hW.apply (y j) k
    rw [hg_eq]
    ring
  have hLh : L h = Zst W h a A B := by
    dsimp [L]; unfold Zst
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have hsep : (∑ y : Fin l → Fin q, (∏ j : Fin l, B (y j)) * g y ^ (h - h) *
        ∏ j : Fin h, f (x j) y) = (∑ k : Fin q, B k * ∏ j : Fin h, W (x j) k) ^ l := by
      simp only [Nat.sub_self, pow_zero, mul_one]
      rw [show (∑ k : Fin q, B k * ∏ j : Fin h, W (x j) k) ^ l =
            ∏ _ : Fin l, ∑ k : Fin q, B k * ∏ j : Fin h, W (x j) k
          by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hswap : (∏ j : Fin h, f (x j) y) = ∏ j : Fin l, ∏ i : Fin h, W (x i) (y j) :=
        Finset.prod_comm
      rw [hswap, ← Finset.prod_mul_distrib]
    rw [hsep, ← Real.rpow_natCast _ l, ← Real.rpow_mul
      (Finset.sum_nonneg fun k _ => mul_nonneg (hB k) (Finset.prod_nonneg fun j _ => hWn (x j) k)),
      show (l : ℝ) * p = (a : ℝ) by dsimp [p]; field_simp [hl_pos.ne'], Real.rpow_natCast]
  have hlc : ∀ r, r + 2 ≤ h → L (r + 1) ^ 2 ≤ L r * L (r + 2) := by
    intro r hr
    let μ : (Fin r → Fin q) → (Fin l → Fin q) → ℝ := fun x y =>
      (∏ j : Fin l, B (y j)) * g y ^ (h - r - 2) * ∏ j : Fin r, f (x j) y
    have hμ_nn : ∀ x y, 0 ≤ μ x y := fun x y =>
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ => hB (y j)) (pow_nonneg (hg_nn y) _))
        (Finset.prod_nonneg fun j _ => hf_nn (x j) y)
    let U : (Fin r → Fin q) → ℝ := fun x =>
      ∑ i : Fin q, A i * (∑ y : Fin l → Fin q, μ x y * f i y * g y) ^ p
    let G0 : (Fin r → Fin q) → ℝ := fun x => ∑ y : Fin l → Fin q, μ x y * g y ^ 2
    let Q : (Fin r → Fin q) → ℝ := fun x =>
      ∑ i : Fin q, ∑ j : Fin q, A i * A j * (∑ y : Fin l → Fin q, μ x y * f i y * f j y) ^ p
    have hU_eq : L (r + 1) = ∑ x : Fin r → Fin q, (∏ j : Fin r, A (x j)) * U x := by
      dsimp [L, U]
      let e : (Fin r → Fin q) × Fin q ≃ (Fin (r + 1) → Fin q) :=
        { toFun := fun ⟨x, i⟩ => Fin.snoc x i
          invFun := fun x => (Fin.init x, x (Fin.last r))
          left_inv := fun ⟨x, i⟩ => by ext <;> simp
          right_inv := fun x => Fin.snoc_init_self x }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show e (x, i) = Fin.snoc x i from rfl]
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      have hsum_y : (∑ y : Fin l → Fin q, (∏ j : Fin l, B (y j)) * g y ^ (h - (r + 1)) *
            ((∏ x_1 : Fin r, f (x x_1) y) * f i y)) =
          ∑ y : Fin l → Fin q, μ x y * f i y * g y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [show h - (r + 1) = (h - r - 2) + 1 by omega, pow_succ]
        dsimp [μ]; ring
      rw [hsum_y]; ring
    have hG_eq : L r = ∑ x : Fin r → Fin q, (∏ j : Fin r, A (x j)) * G0 x ^ p := by
      dsimp [L, G0]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2; refine Finset.sum_congr rfl fun y _ => ?_
      rw [show h - r = (h - r - 2) + 2 by omega, pow_add]; dsimp [μ]; ring
    have hQ_eq : L (r + 2) = ∑ x : Fin r → Fin q, (∏ j : Fin r, A (x j)) * Q x := by
      dsimp [L, Q]
      let e : (Fin r → Fin q) × (Fin q × Fin q) ≃ (Fin (r + 2) → Fin q) :=
        { toFun := fun ⟨x, i, j⟩ => Fin.snoc (Fin.snoc x i) j
          invFun := fun x => (Fin.init (Fin.init x), Fin.init x (Fin.last r), x (Fin.last (r + 1)))
          left_inv := fun ⟨x, i, j⟩ => by ext <;> simp
          right_inv := fun x => by simp [Fin.snoc_init_self] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show e (x, i, j) = Fin.snoc (Fin.snoc x i) j from rfl]
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      have hsum_y : (∑ y : Fin l → Fin q, (∏ j : Fin l, B (y j)) * g y ^ (h - (r + 2)) *
            (((∏ x_1 : Fin r, f (x x_1) y) * f i y) * f j y)) =
          ∑ y : Fin l → Fin q, μ x y * f i y * f j y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [show h - (r + 2) = h - r - 2 by omega]; dsimp [μ]; ring
      rw [hsum_y]; ring
    rw [hU_eq, hG_eq, hQ_eq]
    have hG_nn : ∀ x, 0 ≤ G0 x := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hμ_nn x y) (sq_nonneg _)
    have hQ_nn : ∀ x, 0 ≤ Q x := fun x =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hA i) (hA j))
          (Real.rpow_nonneg (Finset.sum_nonneg fun y _ =>
            mul_nonneg (mul_nonneg (hμ_nn x y) (hf_nn i y)) (hf_nn j y)) p)
    have hsum_le : ∑ x : Fin r → Fin q, (∏ j : Fin r, A (x j)) * U x ≤
        ∑ x : Fin r → Fin q,
          (Real.sqrt ((∏ j : Fin r, A (x j)) * G0 x ^ p)) *
          (Real.sqrt ((∏ j : Fin r, A (x j)) * Q x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hAx : 0 ≤ ∏ j : Fin r, A (x j) := Finset.prod_nonneg fun j _ => hA (x j)
      have h1 : Real.sqrt ((∏ j : Fin r, A (x j)) * G0 x ^ p) *
          Real.sqrt ((∏ j : Fin r, A (x j)) * Q x) =
          (∏ j : Fin r, A (x j)) * (G0 x ^ (p / 2) * Q x ^ ((1 : ℝ) / 2)) := by
        rw [Real.sqrt_mul hAx, Real.sqrt_mul hAx,
            show Real.sqrt (G0 x ^ p) = G0 x ^ (p / 2) by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hG_nn x)]; ring_nf,
            Real.sqrt_eq_rpow (Q x)]
        calc _ = (Real.sqrt (∏ j : Fin r, A (x j)) * Real.sqrt (∏ j : Fin r, A (x j))) *
                 (G0 x ^ (p / 2) * Q x ^ ((1 : ℝ) / 2)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hAx]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (gram_holder_step A hA (μ x) (hμ_nn x) f hf_nn g hg_nn hp) hAx
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : Fin r → Fin q => Real.sqrt ((∏ j : Fin r, A (x j)) * G0 x ^ p))
      (fun x : Fin r → Fin q => Real.sqrt ((∏ j : Fin r, A (x j)) * Q x))
    have hU_nn : 0 ≤ ∑ x : Fin r → Fin q, (∏ j : Fin r, A (x j)) * U x := by
      rw [← hU_eq]; exact hL_nn (r + 1) (by omega)
    have hsq1 : ∑ x : Fin r → Fin q, (Real.sqrt ((∏ j : Fin r, A (x j)) * G0 x ^ p)) ^ 2 =
        ∑ x : Fin r → Fin q, (∏ j : Fin r, A (x j)) * G0 x ^ p :=
      Finset.sum_congr rfl fun x _ => Real.sq_sqrt
        (mul_nonneg (Finset.prod_nonneg fun j _ => hA (x j)) (Real.rpow_nonneg (hG_nn x) p))
    have hsq2 : ∑ x : Fin r → Fin q, (Real.sqrt ((∏ j : Fin r, A (x j)) * Q x)) ^ 2 =
        ∑ x : Fin r → Fin q, (∏ j : Fin r, A (x j)) * Q x :=
      Finset.sum_congr rfl fun x _ => Real.sq_sqrt
        (mul_nonneg (Finset.prod_nonneg fun j _ => hA (x j)) (hQ_nn x))
    rw [hsq1, hsq2] at hcs
    exact (pow_le_pow_left₀ hU_nn hsum_le 2).trans hcs
  have hmain := log_convex_step hL_nn hlc h (by omega) le_rfl
  rw [hL0, hL1, hLh] at hmain
  have hpos_h : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hS_nn : 0 ≤ ∑ i : Fin q, A i * Zst W l (h - 1) (upd W B i) C ^ p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hA i)
      (Real.rpow_nonneg (Zst_nonneg W l (h - 1) (upd W B i) C hWn
        (fun j => mul_nonneg (hB j) (hWn i j)) hC) p)
  have hinv := Real.rpow_le_rpow (pow_nonneg hS_nn h) hmain (inv_nonneg.mpr hpos_h.le)
  have hL0_nn : 0 ≤ Zst W l h B C := Zst_nonneg W l h B C hWn hB hC
  have hLh_nn : 0 ≤ Zst W h a A B := Zst_nonneg W h a A B hWn hA hB
  rw [← Real.rpow_natCast _ h, ← Real.rpow_mul hS_nn, mul_inv_cancel₀ hpos_h.ne', Real.rpow_one,
      Real.mul_rpow (pow_nonneg (Real.rpow_nonneg hL0_nn p) _) hLh_nn,
      ← Real.rpow_natCast _ (h - 1), ← Real.rpow_mul (Real.rpow_nonneg hL0_nn p),
      ← Real.rpow_mul hL0_nn, mul_comm] at hinv
  convert hinv using 3
  dsimp [p]; ring

/-! ### Lemma 3.1 of Huang 2026: two updated endpoints -/

lemma norm_deriv_mono {κ : Type*} [Fintype κ]
    (μ f G : κ → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hf : ∀ y, 0 ≤ f y)
    {c : ℕ} (hc : 2 ≤ c) {α : ℝ} (hα : 0 ≤ α)
    (hG_pos : ∀ y, 0 < G y - α * f y) (hμ_pos : ∃ y, 0 < μ y) :
    (∑ y : κ, μ y * f y * (G y - α * f y) ^ (c - 1)) *
      (∑ y : κ, μ y * G y ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) ≤
    (∑ y : κ, μ y * f y * G y ^ (c - 1)) *
      (∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) := by
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hc_ge1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
  let φ : ℝ → ℝ := fun u => (∑ y : κ, μ y * (G y + u * f y) ^ c) ^ ((c : ℝ)⁻¹)
  have hpos_sum : ∀ u ∈ Set.Icc (-α) 0, 0 < ∑ y : κ, μ y * (G y + u * f y) ^ c := by
    intro u hu; obtain ⟨y0, hy0⟩ := hμ_pos
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hμ y) (pow_nonneg (by
      have := hG_pos y; nlinarith [hf y, hu.1]) c)) ⟨y0, Finset.mem_univ _,
      mul_pos hy0 (pow_pos (by have := hG_pos y0; nlinarith [hf y0, hu.1]) c)⟩
  have hderiv : ∀ u ∈ Set.Icc (-α) 0,
      HasDerivAt φ
        ((∑ y : κ, μ y * f y * (G y + u * f y) ^ (c - 1)) *
         (∑ y : κ, μ y * (G y + u * f y) ^ c) ^ (-(((c - 1 : ℕ) : ℝ) / c))) u := by
    intro u hu
    have hS : HasDerivAt (fun t : ℝ => ∑ y : κ, μ y * (G y + t * f y) ^ c)
        (∑ y : κ, μ y * ((c : ℝ) * (G y + u * f y) ^ (c - 1) * f y)) u := by
      have hterm : ∀ y : κ, HasDerivAt (fun t : ℝ => μ y * (G y + t * f y) ^ c)
          (μ y * ((c : ℝ) * (G y + u * f y) ^ (c - 1) * f y)) u := fun y => by
        have hlin : HasDerivAt (fun t : ℝ => G y + t * f y) (f y) u := by
          simpa using ((hasDerivAt_id u).mul_const (f y)).const_add (G y)
        have hpos_y : 0 < G y + u * f y := by have := hG_pos y; nlinarith [hf y, hu.1]
        have hrp := (hlin.rpow_const (p := (c : ℝ)) (Or.inl hpos_y.ne')).const_mul (μ y)
        have hfn : (fun t : ℝ => μ y * (G y + t * f y) ^ c) =ᶠ[nhds u]
            (fun t : ℝ => μ y * (G y + t * f y) ^ (c : ℝ)) := by
          filter_upwards with t; rw [Real.rpow_natCast]
        have hdr := hrp.congr_of_eventuallyEq hfn
        have hval : μ y * ((c : ℝ) * (G y + u * f y) ^ (c - 1) * f y) =
            μ y * (f y * (c : ℝ) * (G y + u * f y) ^ ((c : ℝ) - 1)) := by
          rw [show (c : ℝ) - 1 = ((c - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one],
              Real.rpow_natCast]; ring
        rw [hval]; exact hdr
      exact HasDerivAt.fun_sum fun y _ => hterm y
    have hpow := hS.rpow_const (p := (c : ℝ)⁻¹) (Or.inl (hpos_sum u hu).ne')
    convert hpow using 1
    rw [show (c : ℝ)⁻¹ - 1 = -(((c - 1 : ℕ) : ℝ) / c) by
      rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]; field_simp [hc_pos.ne']; ring]
    have hfac : ∑ y : κ, μ y * ((c : ℝ) * (G y + u * f y) ^ (c - 1) * f y) =
        (c : ℝ) * ∑ y : κ, μ y * f y * (G y + u * f y) ^ (c - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [hfac]
    rw [show (c : ℝ) * (∑ y : κ, μ y * f y * (G y + u * f y) ^ (c - 1)) * (c : ℝ)⁻¹ =
          ∑ y : κ, μ y * f y * (G y + u * f y) ^ (c - 1) by
            field_simp [hc_pos.ne']
            exact Finset.sum_congr rfl fun x _ => by ring,
        div_eq_mul_inv, mul_comm]
  have hconv : ConvexOn ℝ (Set.Icc (-α) 0) φ := by
    refine ⟨convex_Icc (-α) 0, ?_⟩
    intro u hu v hv a b ha hb hab
    have hsum_eq : ∀ y : κ, G y + (a • u + b • v) * f y =
        a * (G y + u * f y) + b * (G y + v * f y) := fun y => by
      simp only [smul_eq_mul]
      calc G y + (a * u + b * v) * f y
          = (a + b) * G y + (a * u + b * v) * f y := by rw [hab, one_mul]
        _ = _ := by ring
    have hmink := Real.Lp_add_le (s := Finset.univ)
      (f := fun y => (μ y) ^ ((c : ℝ)⁻¹) * (a * (G y + u * f y)))
      (g := fun y => (μ y) ^ ((c : ℝ)⁻¹) * (b * (G y + v * f y))) hc_ge1
    have hval : ∀ (w : ℝ) (hw : ∀ y, 0 ≤ G y + w * f y) (r : ℝ) (hr : 0 ≤ r),
        (∑ y : κ, |(μ y) ^ ((c : ℝ)⁻¹) * (r * (G y + w * f y))| ^ (c : ℝ)) ^ ((c : ℝ)⁻¹) =
        r * φ w := fun w hw r hr => by
      have hterm : ∀ y : κ, |(μ y) ^ ((c : ℝ)⁻¹) * (r * (G y + w * f y))| ^ (c : ℝ) =
          r ^ c * (μ y * (G y + w * f y) ^ c) := fun y => by
        rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hμ y) _) (mul_nonneg hr (hw y))),
            Real.mul_rpow (Real.rpow_nonneg (hμ y) _) (mul_nonneg hr (hw y)),
            ← Real.rpow_mul (hμ y), inv_mul_cancel₀ hc_pos.ne', Real.rpow_one,
            Real.rpow_natCast, mul_pow]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Real.mul_rpow (pow_nonneg hr c) (Finset.sum_nonneg fun y _ => mul_nonneg (hμ y) (pow_nonneg (hw y) c)),
          ← Real.rpow_natCast r c, ← Real.rpow_mul hr, mul_inv_cancel₀ hc_pos.ne', Real.rpow_one]
    have hlhs_eq : (∑ y : κ, |μ y ^ (c : ℝ)⁻¹ * (a * (G y + u * f y)) +
        μ y ^ (c : ℝ)⁻¹ * (b * (G y + v * f y))| ^ (c : ℝ)) ^ ((c : ℝ)⁻¹) =
        φ (a • u + b • v) := by
      congr 1; refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_add, ← hsum_eq y]
      have hnn : 0 ≤ G y + (a • u + b • v) * f y := by
        rw [hsum_eq y]
        have hu' : 0 ≤ G y + u * f y := by have := hG_pos y; nlinarith [hf y, hu.1]
        have hv' : 0 ≤ G y + v * f y := by have := hG_pos y; nlinarith [hf y, hv.1]
        nlinarith
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hμ y) _) hnn),
          Real.mul_rpow (Real.rpow_nonneg (hμ y) _) hnn,
          ← Real.rpow_mul (hμ y), inv_mul_cancel₀ hc_pos.ne', Real.rpow_one, Real.rpow_natCast]
    simp only [one_div] at hmink
    rw [hlhs_eq,
        hval u (fun y => by have := hG_pos y; nlinarith [hf y, hu.1]) a ha,
        hval v (fun y => by have := hG_pos y; nlinarith [hf y, hv.1]) b hb] at hmink
    simpa [smul_eq_mul] using hmink
  have hmono_d : (∑ y : κ, μ y * f y * (G y - α * f y) ^ (c - 1)) *
      (∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (-(((c - 1 : ℕ) : ℝ) / c)) ≤
      (∑ y : κ, μ y * f y * G y ^ (c - 1)) *
      (∑ y : κ, μ y * G y ^ c) ^ (-(((c - 1 : ℕ) : ℝ) / c)) := by
    by_cases hα0 : α = 0
    · subst hα0; simp
    have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hle1 : deriv φ (-α) ≤ slope φ (-α) 0 := by
      have hhas := (hderiv (-α) ⟨le_rfl, by linarith⟩).hasDerivWithinAt (s := Set.Ioo (-α) 0)
      have hlim := (hasDerivWithinAt_iff_tendsto_slope.mp hhas).mono_left
        (nhdsWithin_mono (-α) fun (t : ℝ) (ht : t ∈ Set.Ioo (-α) 0) => ⟨ht, ht.1.ne'⟩)
      rw [← (hderiv (-α) ⟨le_rfl, by linarith⟩).deriv] at hlim
      have : (nhdsWithin (-α) (Set.Ioo (-α) 0)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by linarith)]; exact ⟨le_rfl, by linarith⟩)
      have hle_ev : ∀ᶠ t in nhdsWithin (-α) (Set.Ioo (-α) 0), slope φ (-α) t ≤ slope φ (-α) 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have h1 : 0 < t - (-α) := by linarith [ht.1]
        have h2 : 0 < -t := by linarith [ht.2]
        have hc := hconv.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
          (div_nonneg h2.le hα_pos.le) (div_nonneg h1.le hα_pos.le) (by field_simp [hα_pos.ne']; ring)
        have harg : (-t / α) • (-α) + ((t - (-α)) / α) • (0 : ℝ) = t := by
          simp only [smul_eq_mul]; field_simp [hα_pos.ne']; ring
        rw [harg] at hc
        simp only [slope, vsub_eq_sub, smul_eq_mul, inv_mul_eq_div] at hc ⊢
        rw [div_le_div_iff₀ (by linarith [ht.1]) (by linarith)]
        have : α * φ t ≤ (-t) * φ (-α) + (t + α) * φ 0 := by
          have := mul_le_mul_of_nonneg_left hc hα_pos.le
          have hr : α * (-t / α * φ (-α) + (t - -α) / α * φ 0) = (-t) * φ (-α) + (t + α) * φ 0 := by
            field_simp [hα_pos.ne']; ring
          linarith
        nlinarith
      exact le_of_tendsto hlim hle_ev
    have hle2 : slope φ (-α) 0 ≤ deriv φ 0 := by
      have hhas := (hderiv 0 ⟨by linarith, le_rfl⟩).hasDerivWithinAt (s := Set.Ioo (-α) 0)
      have hlim := (hasDerivWithinAt_iff_tendsto_slope.mp hhas).mono_left
        (nhdsWithin_mono 0 fun (t : ℝ) (ht : t ∈ Set.Ioo (-α) 0) => ⟨ht, ht.2.ne⟩)
      rw [← (hderiv 0 ⟨by linarith, le_rfl⟩).deriv] at hlim
      have : (nhdsWithin (0 : ℝ) (Set.Ioo (-α) 0)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by linarith)]; exact ⟨by linarith, le_rfl⟩)
      have hle_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioo (-α) 0), slope φ (-α) 0 ≤ slope φ 0 t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have h1 : 0 < t + α := by linarith [ht.1]
        have h2 : 0 < -t := by linarith [ht.2]
        have hc := hconv.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
          (div_nonneg h2.le hα_pos.le) (div_nonneg h1.le hα_pos.le) (by field_simp [hα_pos.ne']; ring)
        have harg : (-t / α) • (-α) + ((t + α) / α) • (0 : ℝ) = t := by
          simp only [smul_eq_mul]; field_simp [hα_pos.ne']; ring
        rw [harg] at hc
        simp only [slope, vsub_eq_sub, smul_eq_mul, inv_mul_eq_div] at hc ⊢
        rw [show (φ t - φ 0) / (t - 0) = (φ 0 - φ t) / (-t) by ring_nf]
        rw [div_le_div_iff₀ (by linarith) h2]
        have : α * φ t ≤ (-t) * φ (-α) + (t + α) * φ 0 := by
          have := mul_le_mul_of_nonneg_left hc hα_pos.le
          have hr : α * (-t / α * φ (-α) + (t + α) / α * φ 0) = (-t) * φ (-α) + (t + α) * φ 0 := by
            field_simp [hα_pos.ne']
          linarith
        nlinarith
      exact ge_of_tendsto hlim hle_ev
    have := hle1.trans hle2
    rw [(hderiv (-α) ⟨le_rfl, by linarith⟩).deriv, (hderiv 0 ⟨by linarith, le_rfl⟩).deriv] at this
    simpa [sub_eq_add_neg, neg_mul] using this
  have hp0 : 0 < ∑ y : κ, μ y * (G y - α * f y) ^ c := by
    simpa [sub_eq_add_neg, neg_mul] using hpos_sum (-α) ⟨le_rfl, by linarith⟩
  have hp1 : 0 < ∑ y : κ, μ y * G y ^ c := by
    simpa using hpos_sum 0 ⟨by linarith, le_rfl⟩
  have hmul := mul_le_mul_of_nonneg_right hmono_d
    (mul_nonneg (Real.rpow_nonneg hp0.le (((c - 1 : ℕ) : ℝ) / c))
                (Real.rpow_nonneg hp1.le (((c - 1 : ℕ) : ℝ) / c)))
  have hcan0 : (∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (-(((c - 1 : ℕ) : ℝ) / c)) *
      (∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) = 1 := by
    rw [← Real.rpow_add hp0, neg_add_cancel, Real.rpow_zero]
  have hcan1 : (∑ y : κ, μ y * G y ^ c) ^ (-(((c - 1 : ℕ) : ℝ) / c)) *
      (∑ y : κ, μ y * G y ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) = 1 := by
    rw [← Real.rpow_add hp1, neg_add_cancel, Real.rpow_zero]
  have hl : (∑ y : κ, μ y * f y * (G y - α * f y) ^ (c - 1)) *
      (∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (-(((c - 1 : ℕ) : ℝ) / c)) *
      ((∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) *
       (∑ y : κ, μ y * G y ^ c) ^ (((c - 1 : ℕ) : ℝ) / c)) =
      (∑ y : κ, μ y * f y * (G y - α * f y) ^ (c - 1)) *
      (∑ y : κ, μ y * G y ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) := by
    calc _ = (∑ y : κ, μ y * f y * (G y - α * f y) ^ (c - 1)) *
             ((∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (-(((c - 1 : ℕ) : ℝ) / c)) *
              (∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (((c - 1 : ℕ) : ℝ) / c)) *
             (∑ y : κ, μ y * G y ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) := by ring
      _ = _ := by rw [hcan0, mul_one]
  have hr : (∑ y : κ, μ y * f y * G y ^ (c - 1)) *
      (∑ y : κ, μ y * G y ^ c) ^ (-(((c - 1 : ℕ) : ℝ) / c)) *
      ((∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) *
       (∑ y : κ, μ y * G y ^ c) ^ (((c - 1 : ℕ) : ℝ) / c)) =
      (∑ y : κ, μ y * f y * G y ^ (c - 1)) *
      (∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) := by
    calc _ = (∑ y : κ, μ y * f y * G y ^ (c - 1)) *
             ((∑ y : κ, μ y * G y ^ c) ^ (-(((c - 1 : ℕ) : ℝ) / c)) *
              (∑ y : κ, μ y * G y ^ c) ^ (((c - 1 : ℕ) : ℝ) / c)) *
             (∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) := by ring
      _ = _ := by rw [hcan1, mul_one]
  linarith

lemma triangle_ineq_pos {q : ℕ} (hq : 1 ≤ q)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (hoff : ∀ i j, i ≠ j → W i j = 1)
    (hdiag0 : ∀ i, 0 < W i i) (hdiag1 : ∀ i, W i i ≤ 1)
    {a b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hab : b ≤ a) (hac : c ≤ a)
    (A B C : Fin q → ℝ) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) (hC : ∀ i, 0 < C i) :
    let r := b - 1
    let s := c - 1
    ∑ i : Fin q, A i * Zst W s r (upd W B i) (upd W C i) ^ ((a : ℝ) / (r + s)) ≤
    Zst W b a A B ^ ((s : ℝ) / ((b : ℝ) * (r + s))) *
    Zst W c a A C ^ ((r : ℝ) / ((c : ℝ) * (r + s))) *
    Zst W c b B C ^ (((a : ℝ) * r * s) / ((b : ℝ) * c * (r + s))) := by
  intro r s
  have hWp : ∀ i j, 0 < W i j := fun i j =>
    if h : i = j then h ▸ hdiag0 i else by rw [hoff i j h]; norm_num
  have hWn : ∀ i j, 0 ≤ W i j := fun i j => (hWp i j).le
  have hr_pos : 0 < r := by omega
  have hs_pos : 0 < s := by omega
  have hrs_pos : (0 : ℝ) < (r : ℝ) + s := by positivity
  have hb_pos : (0 : ℝ) < b := by positivity
  have hc_pos : (0 : ℝ) < c := by positivity
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have : Nonempty (Fin r → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  have hder : ∀ i : Fin q,
      Zst W s r (upd W B i) (upd W C i) ≤
      Zst W s r B (upd W C i) *
        (Zst W c r (upd W B i) C / Zst W c r B C) ^ ((s : ℝ) / c) := by
    intro i
    let μ : (Fin r → Fin q) → ℝ := fun y => ∏ j : Fin r, C (y j)
    let f : (Fin r → Fin q) → ℝ := fun y => ∏ j : Fin r, W i (y j)
    let G : (Fin r → Fin q) → ℝ := fun y => ∑ j : Fin q, B j * ∏ k : Fin r, W j (y k)
    let α : ℝ := (1 - W i i) * B i
    have hα : 0 ≤ α := mul_nonneg (by linarith [hdiag1 i]) (hB i).le
    have hGi : ∀ y, G y - α * f y = ∑ j : Fin q, upd W B i j * ∏ k : Fin r, W j (y k) := fun y => by
      have h1 : G y - α * f y =
          (B i * f y - α * f y) + ∑ j ∈ Finset.univ.erase i, B j * ∏ k : Fin r, W j (y k) := by
        dsimp [G]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        change B i * f y + _ - α * f y = _; ring
      have h2 : ∑ j : Fin q, upd W B i j * ∏ k : Fin r, W j (y k) =
          upd W B i i * f y + ∑ j ∈ Finset.univ.erase i, upd W B i j * ∏ k : Fin r, W j (y k) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      rw [h1, h2]
      congr 1
      · dsimp [upd, α]; ring
      · refine Finset.sum_congr rfl fun j hj => by simp [upd, hoff i j (Finset.ne_of_mem_erase hj).symm]
    have hmono := norm_deriv_mono μ f G
      (fun y => Finset.prod_nonneg fun k _ => (hC (y k)).le)
      (fun y => Finset.prod_nonneg fun k _ => hWn i (y k))
      hc hα
      (fun y => by
        rw [hGi]
        exact Finset.sum_pos (fun j _ => mul_pos (mul_pos (hB j) (hWp i j))
          (Finset.prod_pos fun k _ => hWp j (y k))) Finset.univ_nonempty)
      ⟨fun _ => ⟨0, hq⟩, Finset.prod_pos fun _ _ => hC _⟩
    have hsum_eq : ∀ (B' : Fin q → ℝ) (m : ℕ) (useF : Bool),
        ∑ y : Fin r → Fin q, μ y * (if useF then f y else 1) *
          (∑ j : Fin q, B' j * ∏ k : Fin r, W j (y k)) ^ m =
        Zst W m r B' (if useF then upd W C i else C) := fun B' m useF => by
      rw [Zst_symm W hW]; unfold Zst
      refine Finset.sum_congr rfl fun y _ => ?_
      have hprod : ∏ k : Fin r, (if useF then upd W C i else C) (y k) =
          μ y * (if useF then f y else 1) := by
        cases useF
        · simp [μ]
        · simp [upd, μ, f, Finset.prod_mul_distrib]
      rw [hprod]; congr 2; refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; refine Finset.prod_congr rfl fun k _ => (hW.apply j (y k)).symm
    have h1 := hsum_eq (upd W B i) s true
    have h2 := hsum_eq B s true
    have h3 := hsum_eq (upd W B i) c false
    have h4 := hsum_eq B c false
    simp only [Bool.false_eq_true, ite_true, ite_false, mul_one] at h1 h2 h3 h4
    change (∑ y, μ y * f y * (G y - α * f y) ^ s) *
        (∑ y, μ y * G y ^ c) ^ ((s : ℝ) / c) ≤
      (∑ y, μ y * f y * G y ^ s) *
        (∑ y, μ y * (G y - α * f y) ^ c) ^ ((s : ℝ) / c) at hmono
    simp_rw [hGi] at hmono
    rw [h1, h2, h3, h4] at hmono
    have hZpos : 0 < Zst W c r B C := Zst_pos hq W c r B C hWp hB hC
    rw [Real.div_rpow (Zst_pos hq W c r (upd W B i) C hWp
        (fun j => mul_pos (hB j) (hWp i j)) hC).le hZpos.le,
        mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hZpos _)]
    exact hmono
  have hZcb_pos : 0 < Zst W c r B C := Zst_pos hq W c r B C hWp hB hC
  have hstep1 :
      ∑ i : Fin q, A i * Zst W s r (upd W B i) (upd W C i) ^ ((a : ℝ) / (r + s)) ≤
      Zst W c r B C ^ (-((a : ℝ) * s) / ((c : ℝ) * (r + s))) *
      (∑ i : Fin q, A i * Zst W c r (upd W B i) C ^ ((a : ℝ) / c)) ^ ((s : ℝ) / (r + s)) *
      (∑ i : Fin q, A i * Zst W r s (upd W C i) B ^ ((a : ℝ) / r)) ^ ((r : ℝ) / (r + s)) := by
    have h1 :
        ∑ i : Fin q, A i * Zst W s r (upd W B i) (upd W C i) ^ ((a : ℝ) / (r + s)) ≤
        Zst W c r B C ^ (-((a : ℝ) * s) / ((c : ℝ) * (r + s))) *
        ∑ i : Fin q, A i *
          (Zst W c r (upd W B i) C ^ ((a : ℝ) / c)) ^ ((s : ℝ) / (r + s)) *
          (Zst W r s (upd W C i) B ^ ((a : ℝ) / r)) ^ ((r : ℝ) / (r + s)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hBi : ∀ j, 0 < upd W B i j := fun j => mul_pos (hB j) (hWp i j)
      have hCi : ∀ j, 0 < upd W C i j := fun j => mul_pos (hC j) (hWp i j)
      have hmul := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Zst_nonneg W s r (upd W B i) (upd W C i) hWn (fun j => (hBi j).le) (fun j => (hCi j).le))
        (hder i) (div_nonneg (Nat.cast_nonneg a) hrs_pos.le)) (hA i).le
      refine hmul.trans_eq ?_
      have hZ1 := Zst_pos hq W s r B (upd W C i) hWp hB hCi
      have hZ2 := Zst_pos hq W c r (upd W B i) C hWp hBi hC
      rw [Real.mul_rpow hZ1.le (Real.rpow_nonneg (div_nonneg hZ2.le hZcb_pos.le) _),
          ← Real.rpow_mul (div_nonneg hZ2.le hZcb_pos.le),
          Real.div_rpow hZ2.le hZcb_pos.le,
          Zst_symm W hW s r B (upd W C i)]
      rw [show Zst W c r (upd W B i) C ^ ((s : ℝ) / c * ((a : ℝ) / (r + s))) =
            (Zst W c r (upd W B i) C ^ ((a : ℝ) / c)) ^ ((s : ℝ) / (r + s)) by
              rw [← Real.rpow_mul hZ2.le]; congr 1; ring,
          show Zst W r s (upd W C i) B ^ ((a : ℝ) / (r + s)) =
            (Zst W r s (upd W C i) B ^ ((a : ℝ) / r)) ^ ((r : ℝ) / (r + s)) by
              rw [← Real.rpow_mul (by rw [Zst_symm W hW]; exact hZ1.le)]
              congr 1
              have hr_ne : (r : ℝ) ≠ 0 := by positivity
              field_simp [hr_ne, hrs_pos.ne'],
          show (Zst W c r (upd W B i) C ^ ((a : ℝ) / c)) ^ ((s : ℝ) / (r + s)) /
              Zst W c r B C ^ ((s : ℝ) / c * ((a : ℝ) / (r + s))) =
            (Zst W c r (upd W B i) C ^ ((a : ℝ) / c)) ^ ((s : ℝ) / (r + s)) *
              Zst W c r B C ^ (-((a : ℝ) * s) / ((c : ℝ) * (r + s))) by
              rw [div_eq_mul_inv, ← Real.rpow_neg hZcb_pos.le]
              congr 2; field_simp [hc_pos.ne', hrs_pos.ne']]
      ring
    have hhold := weighted_holder (S := (Finset.univ : Finset (Fin 2)))
      (A := A) (fun i => (hA i).le)
      (R := fun k i => if k = 0 then Zst W c r (upd W B i) C ^ ((a : ℝ) / c)
                                else Zst W r s (upd W C i) B ^ ((a : ℝ) / r))
      (fun k _ i => by
        split_ifs
        · exact Real.rpow_nonneg (Zst_nonneg W c r _ C hWn
            (fun j => mul_nonneg (hB j).le (hWn i j)) (fun j => (hC j).le)) _
        · exact Real.rpow_nonneg (Zst_nonneg W r s _ B hWn
            (fun j => mul_nonneg (hC j).le (hWn i j)) (fun j => (hB j).le)) _)
      (η := fun k => if k = 0 then (s : ℝ) / (r + s) else (r : ℝ) / (r + s))
      (fun k _ => by split_ifs <;> positivity)
      (by rw [Fin.sum_univ_two]; simp; field_simp [hrs_pos.ne']; ring)
    simp only [Fin.prod_univ_two, Fin.isValue, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false] at hhold
    have h2 := mul_le_mul_of_nonneg_left hhold
      (Real.rpow_nonneg hZcb_pos.le (-((a : ℝ) * s) / ((c : ℝ) * (r + s))))
    calc _ ≤ _ := h1
      _ ≤ Zst W c r B C ^ (-((a : ℝ) * s) / ((c : ℝ) * (r + s))) *
          ((∑ i : Fin q, A i * Zst W c r (upd W B i) C ^ ((a : ℝ) / c)) ^ ((s : ℝ) / (r + s)) *
           (∑ i : Fin q, A i * Zst W r s (upd W C i) B ^ ((a : ℝ) / r)) ^ ((r : ℝ) / (r + s))) := by
            convert h2 using 2; refine Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by ring
  have hp1 := path_ineq W hW hWn (by omega : 1 ≤ c) hac hb A B C
    (fun i => (hA i).le) (fun i => (hB i).le) (fun i => (hC i).le)
  have hp2 := path_ineq W hW hWn (by omega : 1 ≤ r) (by omega : r ≤ a) hc A C B
    (fun i => (hA i).le) (fun i => (hC i).le) (fun i => (hB i).le)
  rw [show b - 1 = r from rfl] at hp1
  rw [show c - 1 = s from rfl, Zst_symm W hW r c C B] at hp2
  have hS1_nn : 0 ≤ ∑ i : Fin q, A i * Zst W c r (upd W B i) C ^ ((a : ℝ) / c) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hA i).le
      (Real.rpow_nonneg (Zst_nonneg W c r _ C hWn (fun j => mul_nonneg (hB j).le (hWn i j)) (fun j => (hC j).le)) _)
  have hS2_nn : 0 ≤ ∑ i : Fin q, A i * Zst W r s (upd W C i) B ^ ((a : ℝ) / r) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hA i).le
      (Real.rpow_nonneg (Zst_nonneg W r s _ B hWn (fun j => mul_nonneg (hC j).le (hWn i j)) (fun j => (hB j).le)) _)
  have hp1' := Real.rpow_le_rpow hS1_nn hp1 (div_nonneg (Nat.cast_nonneg s) hrs_pos.le)
  have hp2' := Real.rpow_le_rpow hS2_nn hp2 (div_nonneg (Nat.cast_nonneg r) hrs_pos.le)
  have hZba_pos := Zst_pos hq W b a A B hWp hA hB
  have hZca_pos := Zst_pos hq W c a A C hWp hA hC
  have hZcb2_pos := Zst_pos hq W c b B C hWp hB hC
  refine hstep1.trans ?_
  calc Zst W c r B C ^ (-((a : ℝ) * s) / ((c : ℝ) * (r + s))) *
       (∑ i, A i * Zst W c r (upd W B i) C ^ ((a : ℝ) / c)) ^ ((s : ℝ) / (r + s)) *
       (∑ i, A i * Zst W r s (upd W C i) B ^ ((a : ℝ) / r)) ^ ((r : ℝ) / (r + s))
      ≤ Zst W c r B C ^ (-((a : ℝ) * s) / ((c : ℝ) * (r + s))) *
        (Zst W b a A B ^ (b : ℝ)⁻¹ * Zst W c b B C ^ ((a : ℝ) * r / ((c : ℝ) * b))) ^ ((s : ℝ) / (r + s)) *
        (Zst W c a A C ^ (c : ℝ)⁻¹ * Zst W c r B C ^ ((a : ℝ) * s / ((r : ℝ) * c))) ^ ((r : ℝ) / (r + s)) := by
          gcongr
    _ = Zst W b a A B ^ ((s : ℝ) / ((b : ℝ) * (r + s))) *
        Zst W c a A C ^ ((r : ℝ) / ((c : ℝ) * (r + s))) *
        Zst W c b B C ^ (((a : ℝ) * r * s) / ((b : ℝ) * c * (r + s))) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hZba_pos.le _) (Real.rpow_nonneg hZcb2_pos.le _),
              Real.mul_rpow (Real.rpow_nonneg hZca_pos.le _) (Real.rpow_nonneg hZcb_pos.le _),
              ← Real.rpow_mul hZba_pos.le, ← Real.rpow_mul hZcb2_pos.le,
              ← Real.rpow_mul hZca_pos.le, ← Real.rpow_mul hZcb_pos.le]
          have hcancel : Zst W c r B C ^ (-((a : ℝ) * s) / ((c : ℝ) * (r + s))) *
              Zst W c r B C ^ ((a : ℝ) * s / ((r : ℝ) * c) * ((r : ℝ) / (r + s))) = 1 := by
            rw [← Real.rpow_add hZcb_pos]
            have : -((a : ℝ) * s) / ((c : ℝ) * (r + s)) +
                (a : ℝ) * s / ((r : ℝ) * c) * ((r : ℝ) / (r + s)) = 0 := by
              have hr_ne : (r : ℝ) ≠ 0 := by positivity
              field_simp [hr_ne, hc_pos.ne', hrs_pos.ne']; ring
            rw [this, Real.rpow_zero]
          calc _ = (Zst W c r B C ^ (-((a : ℝ) * s) / ((c : ℝ) * (r + s))) *
                    Zst W c r B C ^ ((a : ℝ) * s / ((r : ℝ) * c) * ((r : ℝ) / (r + s)))) *
                   Zst W b a A B ^ ((b : ℝ)⁻¹ * ((s : ℝ) / (r + s))) *
                   Zst W c a A C ^ ((c : ℝ)⁻¹ * ((r : ℝ) / (r + s))) *
                   Zst W c b B C ^ ((a : ℝ) * r / ((c : ℝ) * b) * ((s : ℝ) / (r + s))) := by ring
            _ = _ := by
                  rw [hcancel, one_mul]
                  have hr_ne : (r : ℝ) ≠ 0 := by positivity
                  have he1 : (b : ℝ)⁻¹ * ((s : ℝ) / (r + s)) = (s : ℝ) / ((b : ℝ) * (r + s)) := by
                    field_simp [hb_pos.ne', hrs_pos.ne']
                  have he2 : (c : ℝ)⁻¹ * ((r : ℝ) / (r + s)) = (r : ℝ) / ((c : ℝ) * (r + s)) := by
                    field_simp [hc_pos.ne', hrs_pos.ne']
                  have he3 : (a : ℝ) * r / ((c : ℝ) * b) * ((s : ℝ) / (r + s)) =
                      (a : ℝ) * r * s / ((b : ℝ) * c * (r + s)) := by
                    field_simp [hb_pos.ne', hc_pos.ne', hrs_pos.ne']
                  rw [he1, he2, he3]

/-- Lemma 3.1 of Huang 2026: two updated endpoints (extended to boundary by continuity). -/
theorem triangle_ineq {q : ℕ} (hq : 1 ≤ q)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (hoff : ∀ i j, i ≠ j → W i j = 1)
    (hdiag0 : ∀ i, 0 ≤ W i i) (hdiag1 : ∀ i, W i i ≤ 1)
    {a b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hab : b ≤ a) (hac : c ≤ a)
    (A B C : Fin q → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i) :
    let r := b - 1
    let s := c - 1
    ∑ i : Fin q, A i * Zst W s r (upd W B i) (upd W C i) ^ ((a : ℝ) / (r + s)) ≤
    Zst W b a A B ^ ((s : ℝ) / ((b : ℝ) * (r + s))) *
    Zst W c a A C ^ ((r : ℝ) / ((c : ℝ) * (r + s))) *
    Zst W c b B C ^ (((a : ℝ) * r * s) / ((b : ℝ) * c * (r + s))) := by
  intro r s
  let Wε : ℝ → Matrix (Fin q) (Fin q) ℝ := fun ε i j => if i = j then max (W i i) ε else W i j
  let Aε : ℝ → Fin q → ℝ := fun ε i => A i + ε
  let Bε : ℝ → Fin q → ℝ := fun ε i => B i + ε
  let Cε : ℝ → Fin q → ℝ := fun ε i => C i + ε
  have hWc : Continuous Wε := continuous_pi fun i => continuous_pi fun j => by
    dsimp [Wε]; split_ifs <;> [exact continuous_const.max continuous_id; exact continuous_const]
  have hW0 : Wε 0 = W := by
    ext i j; dsimp [Wε]; split_ifs with h
    · subst h; exact max_eq_left (hdiag0 i)
    · rfl
  have hcont_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro ι s f hf; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hcont_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∏ i ∈ s, f i x) := by
    intro ι s f hf; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have htend_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ) (l : Filter ℝ),
      (∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) →
      Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
    intro ι s f g l hf; classical
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hlim_Z : ∀ (s1 t1 : ℕ) (f g : ℝ → Fin q → ℝ),
      Continuous f → Continuous g →
      Filter.Tendsto (fun ε : ℝ => Zst (Wε ε) s1 t1 (f ε) (g ε))
        (nhds 0) (nhds (Zst W s1 t1 (f 0) (g 0))) := fun s1 t1 f g hf hg => by
    rw [← hW0]
    refine Continuous.tendsto ?_ 0
    unfold Zst
    refine hcont_sum (Finset.univ : Finset (Fin s1 → Fin q)) _ fun x _ => Continuous.mul
      (hcont_prod (Finset.univ : Finset (Fin s1)) _ fun k _ => (continuous_apply (x k)).comp hf)
      (Continuous.pow (hcont_sum (Finset.univ : Finset (Fin q)) _ fun j _ => Continuous.mul
        ((continuous_apply j).comp hg)
        (hcont_prod (Finset.univ : Finset (Fin s1)) _ fun k _ =>
          (continuous_apply j).comp ((continuous_apply (x k)).comp hWc))) t1)
  have hupd_cont : ∀ f : ℝ → Fin q → ℝ, Continuous f → ∀ i : Fin q,
      Continuous (fun ε => upd (Wε ε) (f ε) i) := fun f hf i =>
    continuous_pi fun j => Continuous.mul ((continuous_apply j).comp hf) (by
      dsimp [Wε]; split_ifs <;> [exact continuous_const.max continuous_id; exact continuous_const])
  have hL_tend : Filter.Tendsto
      (fun ε : ℝ => ∑ i : Fin q, Aε ε i * Zst (Wε ε) s r (upd (Wε ε) (Bε ε) i) (upd (Wε ε) (Cε ε) i) ^ ((a : ℝ) / (r + s)))
      (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds (∑ i : Fin q, A i * Zst W s r (upd W B i) (upd W C i) ^ ((a : ℝ) / (r + s)))) := by
    refine htend_sum _ _ _ _ fun i _ => Filter.Tendsto.mul ?_ ?_
    · have hAcont : Continuous (fun ε : ℝ => A i + ε) := continuous_const.add continuous_id
      have hAt := (hAcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
      simpa [Aε] using hAt
    · have hZ := (hlim_Z s r (fun ε => upd (Wε ε) (Bε ε) i) (fun ε => upd (Wε ε) (Cε ε) i)
        (hupd_cont Bε (continuous_pi fun j => by dsimp [Bε]; fun_prop) i)
        (hupd_cont Cε (continuous_pi fun j => by dsimp [Cε]; fun_prop) i)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
      have h0 : upd (Wε 0) (Bε 0) i = upd W B i := by
        ext j; simp [upd, hW0, Bε]
      have h0' : upd (Wε 0) (Cε 0) i = upd W C i := by
        ext j; simp [upd, hW0, Cε]
      rw [h0, h0'] at hZ
      exact (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (a : ℝ) / (r + s))).continuousAt.tendsto.comp hZ
  have hR_tend : Filter.Tendsto
      (fun ε : ℝ =>
        Zst (Wε ε) b a (Aε ε) (Bε ε) ^ ((s : ℝ) / ((b : ℝ) * (r + s))) *
        Zst (Wε ε) c a (Aε ε) (Cε ε) ^ ((r : ℝ) / ((c : ℝ) * (r + s))) *
        Zst (Wε ε) c b (Bε ε) (Cε ε) ^ (((a : ℝ) * r * s) / ((b : ℝ) * c * (r + s))))
      (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds (Zst W b a A B ^ ((s : ℝ) / ((b : ℝ) * (r + s))) *
             Zst W c a A C ^ ((r : ℝ) / ((c : ℝ) * (r + s))) *
             Zst W c b B C ^ (((a : ℝ) * r * s) / ((b : ℝ) * c * (r + s))))) := by
    have h1 := (hlim_Z b a Aε Bε (continuous_pi fun j => by dsimp [Aε]; fun_prop)
      (continuous_pi fun j => by dsimp [Bε]; fun_prop)).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
    have h2 := (hlim_Z c a Aε Cε (continuous_pi fun j => by dsimp [Aε]; fun_prop)
      (continuous_pi fun j => by dsimp [Cε]; fun_prop)).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
    have h3 := (hlim_Z c b Bε Cε (continuous_pi fun j => by dsimp [Bε]; fun_prop)
      (continuous_pi fun j => by dsimp [Cε]; fun_prop)).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
    simp only [show Aε 0 = A by ext i; simp [Aε],
               show Bε 0 = B by ext i; simp [Bε],
               show Cε 0 = C by ext i; simp [Cε]] at h1 h2 h3
    exact (((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp h1).mul
           ((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp h2)).mul
           ((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp h3)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioo 0 1),
      ∑ i : Fin q, Aε ε i * Zst (Wε ε) s r (upd (Wε ε) (Bε ε) i) (upd (Wε ε) (Cε ε) i) ^ ((a : ℝ) / (r + s)) ≤
      Zst (Wε ε) b a (Aε ε) (Bε ε) ^ ((s : ℝ) / ((b : ℝ) * (r + s))) *
      Zst (Wε ε) c a (Aε ε) (Cε ε) ^ ((r : ℝ) / ((c : ℝ) * (r + s))) *
      Zst (Wε ε) c b (Bε ε) (Cε ε) ^ (((a : ℝ) * r * s) / ((b : ℝ) * c * (r + s))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hWε_symm : (Wε ε).IsSymm := by
      rw [Matrix.IsSymm]
      ext i j
      show Wε ε j i = Wε ε i j
      dsimp only [Wε]
      by_cases h : i = j
      · subst h; rw [ite_eq_left rfl]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; exact hW.apply i j
    exact triangle_ineq_pos hq (Wε ε) hWε_symm
      (fun i j hij => by dsimp only [Wε]; rw [ite_eq_right hij]; exact hoff i j hij)
      (fun i => by dsimp only [Wε]; rw [ite_eq_left rfl]; exact lt_of_lt_of_le hε.1 (le_max_right _ _))
      (fun i => by dsimp only [Wε]; rw [ite_eq_left rfl]; exact max_le (hdiag1 i) hε.2.le)
      hb hc hab hac (Aε ε) (Bε ε) (Cε ε)
      (fun i => by dsimp [Aε]; linarith [hA i, hε.1])
      (fun i => by dsimp [Bε]; linarith [hB i, hε.1])
      (fun i => by dsimp [Cε]; linarith [hC i, hε.1])
  have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨le_rfl, zero_le_one⟩)
  exact le_of_tendsto_of_tendsto hL_tend hR_tend hev

/-! ### Theorem 1.1 of Huang 2026: `Z_G(W, λ) ≤ B_G(W, λ)` -/

theorem field_bound_induction {q : ℕ}
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      ((∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → False) ∨
       (1 ≤ q ∧ (∀ i j, i ≠ j → W i j = 1) ∧ (∀ i, 0 ≤ W i i) ∧ (∀ i, W i i ≤ 1))) →
      ∀ (lam : V → Fin q → ℝ), (∀ v i, 0 ≤ lam v i) →
      partFunLoc G W hW lam ≤ boundB G W hW lam := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard ht lam hlam
    classical
    by_cases hne : IsEmpty V
    · unfold partFunLoc boundB
      have he : G.edgeFinset = ∅ := by
        ext e; simp only [Finset.notMem_empty, iff_false]
        induction e using Sym2.ind with | _ u _ => exact IsEmpty.elim hne u
      simp [he]
    rw [not_isEmpty_iff] at hne
    -- Case 1: there exists an isolated vertex `w`
    by_cases hiso : ∃ w : V, G.degree w = 0
    · obtain ⟨w, hw0⟩ := hiso
      let V' := {v : V // v ≠ w}
      let G' : SimpleGraph V' := G.induce {v : V | v ≠ w}
      have hcard' : Fintype.card V' < n := by
        rw [← hcard]; simp only [V', Fintype.card_subtype_compl, Fintype.card_unique]
        have := Fintype.card_pos (α := V); omega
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
      exact mul_le_mul_of_nonneg_left (ih _ hcard' G' rfl (ht.imp_left fun h x y z => h x.1 y.1 z.1) (fun u => lam u.1) (fun u i => hlam u.1 i))
        (Finset.sum_nonneg fun i _ => hlam w i)
    -- Case 2: all vertices have degree ≥ 1. Pick max-degree vertex `w` with degree `a ≥ 1`.
    push Not at hiso
    have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := fun v => Nat.pos_of_ne_zero (hiso v)
    obtain ⟨w, _, hwmax⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v => G.degree v)
      Finset.univ_nonempty
    let a : ℕ := G.degree w
    have ha_pos : 1 ≤ a := hdeg_pos w
    have ha_rpos : (0 : ℝ) < a := by exact_mod_cast ha_pos
    have hmax : ∀ v : V, G.degree v ≤ a := fun v => hwmax v (Finset.mem_univ v)
    let V' := {v : V // v ≠ w}
    let G' : SimpleGraph V' := G.induce {v : V | v ≠ w}
    have hcard' : Fintype.card V' < n := by
      rw [← hcard]; simp only [V', Fintype.card_subtype_compl, Fintype.card_unique]
      have := Fintype.card_pos (α := V); omega
    have hdeg'_nbr : ∀ u : V', G.Adj w u.1 → G'.degree u = G.degree u.1 - 1 := fun u hadj => by
      have hcard_eq : (G'.neighborFinset u).card + 1 = (G.neighborFinset u.1).card := by
        have h1 : (G'.neighborFinset u).image Subtype.val = (G.neighborFinset u.1).erase w := by
          ext x; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
          exact ⟨fun ⟨y, hy, he⟩ => he ▸ ⟨y.2, hy⟩, fun ⟨hxw, hx⟩ => ⟨⟨x, hxw⟩, hx, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, h1,
            Finset.card_erase_add_one ((G.mem_neighborFinset u.1 w).mpr hadj.symm)]
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hcard_eq
      omega
    have hdeg'_non : ∀ u : V', ¬ G.Adj w u.1 → G'.degree u = G.degree u.1 := fun u hna => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => by rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => by
          rw [SimpleGraph.mem_neighborFinset] at hx
          exact ⟨⟨x, fun heq => hna (heq ▸ hx.symm)⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hx, rfl⟩)
    let lam' : Fin q → V' → Fin q → ℝ := fun i u =>
      if G.Adj w u.1 then upd W (lam u.1) i else lam u.1
    have hlam'_nn : ∀ i u j, 0 ≤ lam' i u j := fun i u j => by
      dsimp [lam', upd]; split_ifs
      · exact mul_nonneg (hlam u.1 j) (hWn i j)
      · exact hlam u.1 j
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
    have hIH : partFunLoc G W hW lam ≤ ∑ i : Fin q, lam w i * boundB G' W hW (lam' i) := by
      rw [hZ_split]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (ih _ hcard' G' rfl (ht.imp_left fun h x y z => h x.1 y.1 z.1) (lam' i) (hlam'_nn i)) (hlam w i)
    refine hIH.trans ?_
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
    have hbound_edge : ∀ e ∈ touchEdges,
        (∑ i : Fin q, lam w i * R (Sum.inr e) i) ^ share (Sum.inr e) ≤
        Sym2.lift ⟨fun u v =>
          Zst W (G.degree v.1) (G.degree u.1) (lam u.1) (lam v.1) ^ (((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))⁻¹) *
          (if G.Adj w u.1 then Zst W (G.degree u.1) a (lam w) (lam u.1) ^ (((a : ℝ) * (G.degree u.1 : ℝ) * (G'.degree u : ℝ))⁻¹) else 1) *
          (if G.Adj w v.1 then Zst W (G.degree v.1) a (lam w) (lam v.1) ^ (((a : ℝ) * (G.degree v.1 : ℝ) * (G'.degree v : ℝ))⁻¹) else 1),
          fun u v => by dsimp; rw [Zst_symm W hW, mul_comm (G.degree v.1 : ℝ)]; ring⟩ e := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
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
          obtain ⟨hq, hoff, hdiag0, hdiag1⟩ := ht.resolve_left
            (fun h => h w u.1 v.1 hu hed hv.symm)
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
          refine hpow.trans_eq ?_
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
          refine hpow.trans_eq ?_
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
        ∏ e ∈ touchEdges, Sym2.lift ⟨fun u v =>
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
        fun e he => hbound_edge e he
      generalize touchEdges = T at hf hfg ⊢
      induction T using Finset.induction_on with
      | empty => simp
      | @insert x T hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        exact mul_le_mul (hfg x (Finset.mem_insert_self x T))
          (ih (fun e he => hf e (Finset.mem_insert_of_mem he))
              (fun e he => hfg e (Finset.mem_insert_of_mem he)))
          (Finset.prod_nonneg fun e he => hf e (Finset.mem_insert_of_mem he))
          (le_trans (hf x (Finset.mem_insert_self x T)) (hfg x (Finset.mem_insert_self x T)))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hprod_l hprod_e
      (Finset.prod_nonneg fun e _ => Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hlam w i)
        (hR_nn (Sum.inr e) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, ‹_›, rfl⟩)) i)) _)
      (Finset.prod_nonneg fun u _ => Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hlam w) (hlam u.1)) _))
      hconst_nn).trans_eq ?_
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

theorem potts_local_fields_bound {q : ℕ} (hq : 1 ≤ q)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (hoff : ∀ i j, i ≠ j → W i j = 1)
    (hdiag0 : ∀ i, 0 ≤ W i i) (hdiag1 : ∀ i, W i i ≤ 1) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      ∀ (lam : V → Fin q → ℝ), (∀ v i, 0 ≤ lam v i) →
      partFunLoc G W hW lam ≤ boundB G W hW lam := by
  intro n V _ G hn lam hl
  exact field_bound_induction W hW
    (fun i j => if h : i = j then h ▸ hdiag0 i else by rw [hoff i j h]; norm_num)
    n G hn (.inr ⟨hq, hoff, hdiag0, hdiag1⟩) lam hl

end PottsLocalFields
end PottsFields
