module

public import PottsFields.StabDefs

/-! # Strict Gram and Hölder step (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000


/-- Two distinct rows on two positive-mass points give a positive Gram minor. -/
private lemma gram_det {κ : Type*} [Fintype κ] (μ f g : κ → ℝ)
    (hμ : ∀ y, 0 ≤ μ y) {y z : κ} (hy : 0 < μ y) (hz : 0 < μ z)
    (hne : f y * g z ≠ f z * g y) :
    (∑ i, μ i * f i * g i) ^ 2 < (∑ i, μ i * f i * f i) * (∑ i, μ i * g i * g i) := by
  have h : 0 < ∑ i, ∑ j, μ i * μ j * (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hμ i) (hμ j)) (sq_nonneg _))
      ⟨y, Finset.mem_univ _, Finset.sum_pos' (fun j _ => mul_nonneg (mul_nonneg (hμ y) (hμ j)) (sq_nonneg _))
      ⟨z, Finset.mem_univ _, mul_pos (mul_pos hy hz) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩⟩
  have hid : (∑ i, ∑ j, μ i * μ j * (f i * g j - f j * g i) ^ 2) =
      (∑ i, μ i * f i * f i) * (∑ i, μ i * g i * g i) +
      (∑ i, μ i * g i * g i) * (∑ i, μ i * f i * f i) -
      2 * ((∑ i, μ i * f i * g i) * (∑ i, μ i * f i * g i)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

private lemma holder_strict {ι : Type*} [Fintype ι] (A v : ι → ℝ)
    (hA : ∀ i, 0 < A i) (hv : ∀ i, 0 ≤ v i) (T : ι → ι → ℝ) (ht : ∀ i j, 0 ≤ T i j)
    {a b : ι} (hd : T a b ^ 2 < T a a * T b b)
    {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (hpr : 1 / p + 1 / r = 1)
    (hn : ∑ i, A i * v i ^ r = 1) :
    ∑ i, ∑ j, A i * A j * (v i * v j) * T i j <
      (∑ i, ∑ j, A i * A j * T i j ^ p) ^ (1 / p) := by
  let Q := ∑ i, ∑ j, A i * A j * T i j ^ p
  have hta : 0 < T a a := by
    by_contra! h; linarith [mul_nonpos_of_nonpos_of_nonneg h (ht b b), sq_nonneg (T a b)]
  have hQ : 0 < Q := Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_pos (hA i) (hA j)).le (Real.rpow_nonneg (ht i j) _))
    ⟨a, Finset.mem_univ _, Finset.sum_pos' (fun j _ =>
      mul_nonneg (mul_pos (hA a) (hA j)).le (Real.rpow_nonneg (ht a j) _))
      ⟨a, Finset.mem_univ _, mul_pos (mul_pos (hA a) (hA a)) (Real.rpow_pos_of_pos hta _)⟩⟩
  let X : ι × ι → ℝ := fun t => T t.1 t.2 ^ p / Q
  let Y : ι × ι → ℝ := fun t => v t.1 ^ r * v t.2 ^ r
  let D : ι × ι → ℝ := fun t => A t.1 * A t.2
  have hX : ∀ t, 0 ≤ X t := fun t => div_nonneg (Real.rpow_nonneg (ht _ _) _) hQ.le
  have hY : ∀ t, 0 ≤ Y t := fun t => mul_nonneg (Real.rpow_nonneg (hv _) _) (Real.rpow_nonneg (hv _) _)
  have hD : ∀ t, 0 < D t := fun t => mul_pos (hA _) (hA _)
  have hex : ∃ t, X t ≠ Y t := by
    by_contra! he
    have hm : X (a,b) * X (a,b) = X (a,a) * X (b,b) := by simp only [he, Y]; ring
    dsimp [X] at hm
    rw [div_mul_div_comm, div_mul_div_comm,
        div_left_inj₀ (mul_pos hQ hQ).ne', ← Real.mul_rpow (ht a b) (ht a b),
        ← Real.mul_rpow (ht a a) (ht b b), ← sq] at hm
    exact (Real.rpow_lt_rpow (sq_nonneg _) hd hp).ne hm
  obtain ⟨t,ht'⟩ := hex
  have hpp : 0 < 1 / p := by positivity
  have hrr : 0 < 1 / r := by positivity
  have hsum : (∑ k, D k * (X k ^ (1 / p) * Y k ^ (1 / r))) <
      ∑ k, D k * (1 / p * X k + 1 / r * Y k) := by
    exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left
      (Real.geom_mean_le_arith_mean2_weighted hpp.le hrr.le (hX k) (hY k) hpr) (hD k).le)
      ⟨t, Finset.mem_univ _, mul_lt_mul_of_pos_left
        ((Real.geom_mean_le_arith_mean2_weighted hpp.le hrr.le (hX t) (hY t) hpr).lt_of_ne
          (mt (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hpp hrr (hX t) (hY t) hpr).mp ht')) (hD t)⟩
  have hsx : (∑ k, D k * X k) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [D, X, ← mul_div_assoc, ← Finset.sum_div]; exact div_self hQ.ne'
  have hsy : (∑ k, D k * Y k) = 1 := by
    rw [Fintype.sum_prod_type]
    calc _ = (∑ i, A i * v i ^ r) * (∑ i, A i * v i ^ r) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            dsimp [D, Y]; ring
         _ = _ := by rw [hn, one_mul]
  have hright : (∑ k, D k * (1 / p * X k + 1 / r * Y k)) = 1 := by
    simp only [mul_add, mul_left_comm (D _) (1 / _), Finset.sum_add_distrib, ← Finset.mul_sum,
      hsx, hsy, mul_one, hpr]
  rw [hright, Fintype.sum_prod_type] at hsum
  change _ < Q ^ (1 / p)
  apply (div_lt_one (Real.rpow_pos_of_pos hQ (1 / p))).mp
  refine lt_of_eq_of_lt ?_ hsum
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp [D,X,Y]
  rw [Real.div_rpow (Real.rpow_nonneg (ht i j) _) hQ.le,
    Real.mul_rpow (Real.rpow_nonneg (hv i) _) (Real.rpow_nonneg (hv j) _),
    ← Real.rpow_mul (ht i j), ← Real.rpow_mul (hv i), ← Real.rpow_mul (hv j),
    mul_one_div_cancel hp.ne', mul_one_div_cancel hr.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one]
  ring

lemma gram_strict {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i)
    (μ : κ → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (f : ι → κ → ℝ) (hf : ∀ i y, 0 ≤ f i y)
    (g : κ → ℝ) (hg : ∀ y, 0 ≤ g y)
    (hAp : ∀ i, 0 < A i)
    {a b : ι} {y z : κ} (hy : 0 < μ y) (hz : 0 < μ z) (hgy : 0 < g y) (hby : 0 < f b y)
    (hne : f a y * f b z ≠ f a z * f b y)
    {p : ℝ} (hpgt : 1 < p) :
    ∑ i : ι, A i * (∑ y : κ, μ y * f i y * g y) ^ p <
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
  have hG0 : 0 < G0 := Finset.sum_pos' (fun t _ => mul_nonneg (hμ t) (sq_nonneg _))
    ⟨y, Finset.mem_univ _, mul_pos hy (sq_pos_of_pos hgy)⟩
  have hSpos : 0 < S := Finset.sum_pos' (fun i _ => mul_nonneg (hA i) (Real.rpow_nonneg (hu_nn i) _))
    ⟨b, Finset.mem_univ _, mul_pos (hAp b) (Real.rpow_pos_of_pos
      (Finset.sum_pos' (fun t _ => mul_nonneg (mul_nonneg (hμ t) (hf b t)) (hg t))
        ⟨y, Finset.mem_univ _, mul_pos (mul_pos hy hby) hgy⟩) _)⟩
  have hCS : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) →
      (∑ i : ι, A i * v i * u i) ^ 2 ≤
      G0 * ∑ i : ι, ∑ j : ι, A i * A j * (v i * v j) * T i j := by
    intro v _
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
  have hd : T a b ^ 2 < T a a * T b b := gram_det μ (f a) (f b) hμ hy hz hne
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
  have hhold := holder_strict A v hAp hv_nn T hT_nn hd (by linarith : 0 < p) hp'_pos hconj hv_norm
  have hcs := hCS v hv_nn
  rw [hvu, ← Real.rpow_natCast (S ^ _), ← Real.rpow_mul hSpos.le] at hcs
  have hstep : S ^ (2 / p) < G0 * (∑ i : ι, ∑ j : ι, A i * A j * T i j ^ p) ^ (1 / p) := by
    have hmul := mul_lt_mul_of_pos_left hhold hG0
    convert hcs.trans_lt hmul using 2; ring
  have hsum_nn : 0 ≤ ∑ i : ι, ∑ j : ι, A i * A j * T i j ^ p :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hA i) (hA j)) (Real.rpow_nonneg (hT_nn i j) p)
  have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg hSpos.le _) hstep (show (0 : ℝ) < p / 2 by linarith)
  rw [← Real.rpow_mul hSpos.le,
      show (2 / p) * (p / 2) = 1 by field_simp [show p ≠ 0 by linarith], Real.rpow_one,
      Real.mul_rpow hG0_nn (Real.rpow_nonneg hsum_nn _),
      ← Real.rpow_mul hsum_nn,
      show (1 / p) * (p / 2) = 1 / 2 by field_simp [show p ≠ 0 by linarith]] at hrpow
  exact hrpow

end PottsFields.PottsLocalFields.Stability
