module

public import PottsFields.StabGram

/-! # Strict path estimate (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000


private lemma strict_lc {h : ℕ} (hh : 2 ≤ h) {L : ℕ → ℝ} (hn : ∀ r ≤ h, 0 ≤ L r)
    (hl : ∀ r, r + 2 ≤ h → L (r + 1)^2 ≤ L r * L (r+2) ∧ (r = 0 → L (r+1)^2 < L r * L (r+2))) :
    L 1 ^ h < L 0 ^ (h - 1) * L h := by
  have hl1 := (hl 0 hh).2 rfl
  let M : ℕ → ℝ := fun r => if r = 1 then Real.sqrt (L 0 * L 2) else L r
  have h1 : L 1 < M 1 := by
    simp only [M, ite_true]; exact Real.lt_sqrt_of_sq_lt hl1
  have hle : ∀ r, L r ≤ M r := fun r => by
    by_cases hr : r = 1
    · subst r; exact h1.le
    · simp [M, hr]
  have hm : ∀ r ≤ h, 0 ≤ M r := fun r hr => (hn r hr).trans (hle r)
  have hc : ∀ r, r + 2 ≤ h → M (r + 1) ^ 2 ≤ M r * M (r + 2) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst r
      simpa [M] using (Real.sq_sqrt (mul_nonneg (hn 0 (by omega)) (hn 2 hh))).le
    rw [show M (r+1) = L (r+1) from ite_eq_right (by omega)]
    exact (hl r hr).1.trans (mul_le_mul (hle _) (hle _) (hn _ hr) (hm _ (by omega)))
  have hb := log_convex_step hm hc h (by omega) le_rfl
  rw [show M 0 = L 0 from ite_eq_right (by omega), show M h = L h from ite_eq_right (by omega)] at hb
  exact (pow_lt_pow_left₀ h1 (hn 1 (by omega)) (by omega : h ≠ 0)).trans_le hb

theorem path_strict {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j)
    {a l h : ℕ} (hl : 1 ≤ l) (hla : l < a) (hh : 2 ≤ h)
    (A B C : Fin q → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i)
    (hAp : ∀ i, 0 < A i) (hBp : ∀ i, 0 < B i)
    (i j : Fin q) (h1 : W j i = 1)
    (hm : W i i ^ l * W j j ^ l ≠ W i j ^ l * W j i ^ l)
    (hgi : 0 < ∑ k, C k * W k i ^ l) (hgj : 0 < ∑ k, C k * W k j ^ l) :
    ∑ i : Fin q, A i * Zst W l (h - 1) (upd W B i) C ^ ((a : ℝ) / l) <
    Zst W h a A B ^ ((h : ℝ)⁻¹) *
    Zst W l h B C ^ (((a : ℝ) * (h - 1 : ℕ)) / ((l : ℝ) * h)) := by
  let p : ℝ := (a : ℝ) / l
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hpgt : 1 < p := (one_lt_div hl_pos).mpr (by exact_mod_cast hla)
  have hp : 1 ≤ p := hpgt.le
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
  have hlc : ∀ r, r + 2 ≤ h →
      L (r + 1)^2 ≤ L r * L (r+2) ∧ (r = 0 → L (r+1)^2 < L r * L (r+2)) := by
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
    have hs : ∀ x : Fin r → Fin q, (∏ j : Fin r, A (x j)) * U x ≤
        (Real.sqrt ((∏ j : Fin r, A (x j)) * G0 x ^ p)) *
        (Real.sqrt ((∏ j : Fin r, A (x j)) * Q x)) ∧
        (r = 0 → (∏ j : Fin r, A (x j)) * U x <
        (Real.sqrt ((∏ j : Fin r, A (x j)) * G0 x ^ p)) *
        (Real.sqrt ((∏ j : Fin r, A (x j)) * Q x))) := by
      intro x
      have hAx : 0 ≤ ∏ j : Fin r, A (x j) := Finset.prod_nonneg fun j _ => hA (x j)
      have hsqrt : Real.sqrt ((∏ j : Fin r, A (x j)) * G0 x ^ p) *
          Real.sqrt ((∏ j : Fin r, A (x j)) * Q x) =
          (∏ j : Fin r, A (x j)) * (G0 x ^ (p / 2) * Q x ^ ((1 : ℝ) / 2)) := by
        rw [Real.sqrt_mul hAx, Real.sqrt_mul hAx,
            show Real.sqrt (G0 x ^ p) = G0 x ^ (p / 2) by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hG_nn x)]; ring_nf,
            Real.sqrt_eq_rpow (Q x)]
        calc _ = (Real.sqrt (∏ j : Fin r, A (x j)) * Real.sqrt (∏ j : Fin r, A (x j))) *
                 (G0 x ^ (p / 2) * Q x ^ ((1 : ℝ) / 2)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hAx]
      rw [hsqrt]
      constructor
      · exact mul_le_mul_of_nonneg_left (gram_holder_step A hA (μ x) (hμ_nn x) f hf_nn g hg_nn hp) hAx
      intro hr0
      have : IsEmpty (Fin r) := by rw [hr0]; infer_instance
      have hμ : ∀ k : Fin q, 0 < g (fun _ => k) → 0 < μ x (fun _ => k) := by
        intro k hk
        unfold μ
        exact mul_pos (mul_pos (Finset.prod_pos fun _ _ => hBp k) (pow_pos hk _))
          (by rw [Finset.prod_of_isEmpty]; exact one_pos) -- no prefix when r=0
      have hfi : ∀ u v : Fin q, f u (fun _ => v) = W u v ^ l := by
        intro u v; simp [f]
      have hy : 0 < g (fun _ => i) := by simpa only [g, hfi] using hgi
      have hz : 0 < g (fun _ => j) := by simpa only [g, hfi] using hgj
      refine mul_lt_mul_of_pos_left (gram_strict A hA (μ x) (hμ_nn x) f hf_nn g hg_nn hAp
        (a := i) (b := j) (hμ i hy) (hμ j hz) hy ?_ ?_ hpgt)
        (Finset.prod_pos fun _ _ => hAp _)
      · rw [hfi, h1, one_pow]; exact one_pos
      · simpa only [hfi] using hm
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
    constructor
    · exact (pow_le_pow_left₀ hU_nn (Finset.sum_le_sum fun x _ => (hs x).1) 2).trans hcs
    intro hr0
    exact (pow_lt_pow_left₀ (Finset.sum_lt_sum (fun x _ => (hs x).1)
      ⟨fun _ => i, Finset.mem_univ _, (hs _).2 hr0⟩) hU_nn (by decide : (2 : ℕ) ≠ 0)).trans_le hcs
  have hmain := strict_lc hh hL_nn hlc
  rw [hL0, hL1, hLh] at hmain
  have hpos_h : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hS_nn : 0 ≤ ∑ i : Fin q, A i * Zst W l (h - 1) (upd W B i) C ^ p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hA i)
      (Real.rpow_nonneg (Zst_nonneg W l (h - 1) (upd W B i) C hWn
        (fun j => mul_nonneg (hB j) (hWn i j)) hC) p)
  have hinv := Real.rpow_lt_rpow (pow_nonneg hS_nn h) hmain (inv_pos.mpr hpos_h)
  have hL0_nn : 0 ≤ Zst W l h B C := Zst_nonneg W l h B C hWn hB hC
  have hLh_nn : 0 ≤ Zst W h a A B := Zst_nonneg W h a A B hWn hA hB
  rw [← Real.rpow_natCast _ h, ← Real.rpow_mul hS_nn, mul_inv_cancel₀ hpos_h.ne', Real.rpow_one,
      Real.mul_rpow (pow_nonneg (Real.rpow_nonneg hL0_nn p) _) hLh_nn,
      ← Real.rpow_natCast _ (h - 1), ← Real.rpow_mul (Real.rpow_nonneg hL0_nn p),
      ← Real.rpow_mul hL0_nn, mul_comm] at hinv
  convert hinv using 3
  dsimp [p]; ring

end PottsFields.PottsLocalFields.Stability
