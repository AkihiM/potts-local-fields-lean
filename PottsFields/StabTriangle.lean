module

public import PottsFields.StabPath

/-! # Strict triangle estimate up to the boundary (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000

private lemma norm_deriv_nn {κ : Type*} [Fintype κ]
    (μ f G : κ → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hf : ∀ y, 0 ≤ f y)
    {c : ℕ} (hc : 2 ≤ c) {α : ℝ} (hα : 0 ≤ α)
    (hG_pos : ∀ y, 0 ≤ G y - α * f y) (hμ_pos : ∃ y, 0 < μ y) :
    (∑ y : κ, μ y * f y * (G y - α * f y) ^ (c - 1)) *
      (∑ y : κ, μ y * G y ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) ≤
    (∑ y : κ, μ y * f y * G y ^ (c - 1)) *
      (∑ y : κ, μ y * (G y - α * f y) ^ c) ^ (((c - 1 : ℕ) : ℝ) / c) := by
  let L : ℝ → ℝ := fun t => (∑ y, μ y * f y * ((G y + t) - α * f y) ^ (c - 1)) *
      (∑ y, μ y * (G y + t) ^ c) ^ (((c - 1 : ℕ) : ℝ) / c)
  let R : ℝ → ℝ := fun t => (∑ y, μ y * f y * (G y + t) ^ (c - 1)) *
      (∑ y, μ y * ((G y + t) - α * f y) ^ c) ^ (((c - 1 : ℕ) : ℝ) / c)
  have hL : Continuous L := by unfold L; fun_prop (disch := right; positivity)
  have hR : Continuous R := by unfold R; fun_prop (disch := right; positivity)
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), L t ≤ R t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    exact norm_deriv_mono μ f (fun y => G y + t) hμ hf hc hα
      (fun y => by linarith [hG_pos y]) hμ_pos
  have h0 : L 0 ≤ R 0 := le_of_tendsto_of_tendsto
    (hL.continuousWithinAt.tendsto) (hR.continuousWithinAt.tendsto) hle
  simpa only [L,R,add_zero] using h0

lemma path_two {q d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (C : Fin q → ℝ) (hC : ∀ i, 0 ≤ C i)
    {i j : Fin q} (hne : i ≠ j) (hi : 0 < C i) (hj : 0 < C j) :
    let r := d - 1
    let U : Fin q → ℝ := fun _ => 1
    ∑ i, U i * Zst (W q x) r r (upd (W q x) U i) C ^ ((d : ℝ) / r) <
    Zst (W q x) d d U U ^ ((d : ℝ)⁻¹) *
    Zst (W q x) r d U C ^ (((d : ℝ) * r) / ((r : ℝ) * d)) := by
  intro r U
  refine path_strict (W q x) (symm q x) (wn q hx) (by omega : 1 ≤ r) (by omega : r < d)
    hd U U C (fun _ => zero_le_one) (fun _ => zero_le_one) hC
    (fun _ => one_pos) (fun _ => one_pos) i j (off j i hne.symm) ?_ ?_ ?_
  · rw [diag, diag, off i j hne, off j i hne.symm, one_pow, one_mul]
    rw [← pow_add]
    exact (pow_lt_one₀ hx hx1 (by omega : r + r ≠ 0)).ne
  · exact Finset.sum_pos' (fun k _ => mul_nonneg (hC _) (pow_nonneg (wn q hx k i) _))
      ⟨j, Finset.mem_univ _, mul_pos hj (by rw [off j i hne.symm, one_pow]; exact one_pos)⟩
  · exact Finset.sum_pos' (fun k _ => mul_nonneg (hC _) (pow_nonneg (wn q hx k j) _))
      ⟨i, Finset.mem_univ _, mul_pos hi (by rw [off i j hne, one_pow]; exact one_pos)⟩

lemma triangle_aux {q : ℕ} (hq : 1 ≤ q)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (hoff : ∀ i j, i ≠ j → W i j = 1)
    (hWn : ∀ i j, 0 ≤ W i j) (hdiag1 : ∀ i, W i i ≤ 1)
    {a b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (_hab : b ≤ a) (hac : c ≤ a)
    (A B C : Fin q → ℝ) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) (hC : ∀ i, 0 < C i)
    (hz : ∀ s t, 0 < Zst W s t B C)
    (hz1 : 0 < Zst W b a A B)
    (hp2 : ∑ i, A i * Zst W (b-1) (c-1) (upd W C i) B ^ ((a : ℝ) / (b-1 : ℕ)) <
      Zst W c a A C ^ ((c : ℝ)⁻¹) *
      Zst W (b-1) c C B ^ (((a : ℝ) * (c - 1 : ℕ)) / (((b-1 : ℕ) : ℝ) * c))) :
    let r := b - 1
    let s := c - 1
    ∑ i : Fin q, A i * Zst W s r (upd W B i) (upd W C i) ^ ((a : ℝ) / (r + s)) <
    Zst W b a A B ^ ((s : ℝ) / ((b : ℝ) * (r + s))) *
    Zst W c a A C ^ ((r : ℝ) / ((c : ℝ) * (r + s))) *
    Zst W c b B C ^ (((a : ℝ) * r * s) / ((b : ℝ) * c * (r + s))) := by
  intro r s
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
    have hmono := norm_deriv_nn μ f G
      (fun y => Finset.prod_nonneg fun k _ => (hC (y k)).le)
      (fun y => Finset.prod_nonneg fun k _ => hWn i (y k))
      hc hα
      (fun y => by
        rw [hGi]
        exact Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (hB j).le (hWn i j))
          (Finset.prod_nonneg fun k _ => hWn j (y k))))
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
    have hZpos := hz c r
    rw [Real.div_rpow (Zst_nonneg W c r (upd W B i) C hWn
        (fun j => mul_nonneg (hB j).le (hWn i j)) (fun j => (hC j).le)) hZpos.le,
        mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hZpos _)]
    exact hmono
  have hZcb_pos := hz c r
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
      have hBi : ∀ j, 0 ≤ upd W B i j := fun j => mul_nonneg (hB j).le (hWn i j)
      have hCi : ∀ j, 0 ≤ upd W C i j := fun j => mul_nonneg (hC j).le (hWn i j)
      have hmul := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Zst_nonneg W s r (upd W B i) (upd W C i) hWn hBi hCi)
        (hder i) (div_nonneg (Nat.cast_nonneg a) hrs_pos.le)) (hA i).le
      refine hmul.trans_eq ?_
      have hZ1 := Zst_nonneg W s r B (upd W C i) hWn (fun j => (hB j).le) hCi
      have hZ2 := Zst_nonneg W c r (upd W B i) C hWn hBi (fun j => (hC j).le)
      rw [Real.mul_rpow hZ1 (Real.rpow_nonneg (div_nonneg hZ2 hZcb_pos.le) _),
          ← Real.rpow_mul (div_nonneg hZ2 hZcb_pos.le),
          Real.div_rpow hZ2 hZcb_pos.le,
          Zst_symm W hW s r B (upd W C i)]
      rw [show Zst W c r (upd W B i) C ^ ((s : ℝ) / c * ((a : ℝ) / (r + s))) =
            (Zst W c r (upd W B i) C ^ ((a : ℝ) / c)) ^ ((s : ℝ) / (r + s)) by
              rw [← Real.rpow_mul hZ2]; congr 1; ring,
          show Zst W r s (upd W C i) B ^ ((a : ℝ) / (r + s)) =
            (Zst W r s (upd W C i) B ^ ((a : ℝ) / r)) ^ ((r : ℝ) / (r + s)) by
              rw [← Real.rpow_mul (by rw [Zst_symm W hW]; exact hZ1)]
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
  rw [show b - 1 = r from rfl] at hp1
  rw [show b - 1 = r from rfl, show c - 1 = s from rfl, Zst_symm W hW r c C B] at hp2
  have hS1_nn : 0 ≤ ∑ i : Fin q, A i * Zst W c r (upd W B i) C ^ ((a : ℝ) / c) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hA i).le
      (Real.rpow_nonneg (Zst_nonneg W c r _ C hWn (fun j => mul_nonneg (hB j).le (hWn i j)) (fun j => (hC j).le)) _)
  have hS2_nn : 0 ≤ ∑ i : Fin q, A i * Zst W r s (upd W C i) B ^ ((a : ℝ) / r) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hA i).le
      (Real.rpow_nonneg (Zst_nonneg W r s _ B hWn (fun j => mul_nonneg (hC j).le (hWn i j)) (fun j => (hB j).le)) _)
  have hp1' := Real.rpow_le_rpow hS1_nn hp1 (div_nonneg (Nat.cast_nonneg s) hrs_pos.le)
  have hp2' := Real.rpow_lt_rpow hS2_nn hp2 (div_pos (by positivity : 0 < (r : ℝ)) hrs_pos)
  have hZba_pos := hz1
  have hZca_pos := Zst_nonneg W c a A C hWn (fun j => (hA j).le) (fun j => (hC j).le)
  have hZcb2_pos := hz c b
  refine hstep1.trans_lt ?_
  calc Zst W c r B C ^ (-((a : ℝ) * s) / ((c : ℝ) * (r + s))) *
       (∑ i, A i * Zst W c r (upd W B i) C ^ ((a : ℝ) / c)) ^ ((s : ℝ) / (r + s)) *
       (∑ i, A i * Zst W r s (upd W C i) B ^ ((a : ℝ) / r)) ^ ((r : ℝ) / (r + s))
      < Zst W c r B C ^ (-((a : ℝ) * s) / ((c : ℝ) * (r + s))) *
        (Zst W b a A B ^ (b : ℝ)⁻¹ * Zst W c b B C ^ ((a : ℝ) * r / ((c : ℝ) * b))) ^ ((s : ℝ) / (r + s)) *
        (Zst W c a A C ^ (c : ℝ)⁻¹ * Zst W c r B C ^ ((a : ℝ) * s / ((r : ℝ) * c))) ^ ((r : ℝ) / (r + s)) := by
          exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
            (mul_le_mul_of_nonneg_left hp1' (Real.rpow_nonneg hZcb_pos.le _))
            hp2' (Real.rpow_nonneg hS2_nn _)
            (mul_pos (Real.rpow_pos_of_pos hZcb_pos _) (Real.rpow_pos_of_pos
              (mul_pos (Real.rpow_pos_of_pos hz1 _) (Real.rpow_pos_of_pos hZcb2_pos _)) _))
    _ = Zst W b a A B ^ ((s : ℝ) / ((b : ℝ) * (r + s))) *
        Zst W c a A C ^ ((r : ℝ) / ((c : ℝ) * (r + s))) *
        Zst W c b B C ^ (((a : ℝ) * r * s) / ((b : ℝ) * c * (r + s))) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hZba_pos.le _) (Real.rpow_nonneg hZcb2_pos.le _),
              Real.mul_rpow (Real.rpow_nonneg hZca_pos _) (Real.rpow_nonneg hZcb_pos.le _),
              ← Real.rpow_mul hZba_pos.le, ← Real.rpow_mul hZcb2_pos.le,
              ← Real.rpow_mul hZca_pos, ← Real.rpow_mul hZcb_pos.le]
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

end PottsFields.PottsLocalFields.Stability
