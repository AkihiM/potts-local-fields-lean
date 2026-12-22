module

public import PottsFields.StabTriangle

/-! # The binary endpoint and the two local deficits (Theorem 4.1)
The path, triangle and deletion calculations in the stability files adapt
the proofs in PottsFields.PottsLocalFields (Huang, Apache-2.0).
-/

@[expose] public noncomputable section

namespace PottsFields.PottsLocalFields.Stability

open scoped Matrix BigOperators
open Filter Topology
set_option maxHeartbeats 2400000


def U (q : ℕ) : Fin q → ℝ := fun _ => 1
def row (q : ℕ) (x : ℝ) (i : Fin q) : Fin q → ℝ := upd (W q x) (U q) i

lemma row_eq {q : ℕ} {x : ℝ} (i j : Fin q) : row q x i j = W q x i j := one_mul _

lemma other {q : ℕ} (hq : 2 ≤ q) (i : Fin q) : ∃ j, i ≠ j := by
  let k : Fin q := ⟨0, by omega⟩
  by_cases hi : i = k
  · exact ⟨⟨1, by omega⟩, by rw [hi]; simp [k]⟩
  · exact ⟨k, hi⟩

private lemma z_binary {r t : ℕ} (ht : 0 < t) (i : Fin 2) (B : Fin 2 → ℝ) :
    Zst (W 2 0) r t B (row 2 0 i) = B i ^ r := by
  obtain ⟨j,hij⟩ := other le_rfl i
  have two : ∀ k, k ≠ i → k = j := by
    intro k hk; omega
  rw [Zst_symm _ (symm 2 0)]
  unfold Zst
  rw [Finset.sum_eq_single (fun _ => j)]
  · have hsum : ∑ k, B k * ∏ _ : Fin t, W 2 0 j k = B i := by
      rw [Finset.sum_eq_single i]
      · simp [off j i hij.symm]
      · intro k _ hk
        rw [two k hk, diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow ht.ne', mul_zero]
      · simp
    rw [hsum]; simp [row_eq, off i j hij]
  · intro σ _ hne
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
    have heq : σ k = i := by by_contra h; exact hk (two _ h)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [heq, row_eq, diag]), zero_mul]
  · simp

private lemma binary_den {d : ℕ} (hd : 2 ≤ d) :
    1 < Zst (W 2 0) d d (U 2) (U 2) := by
  let t : Fin 2 → (Fin d → Fin 2) := fun i _ => i
  have hin : Function.Injective t := fun _ _ he => congrFun he ⟨0, by omega⟩
  unfold Zst
  refine lt_of_lt_of_le (b := ∑ σ ∈ (Finset.univ.image t), (∏ a, U 2 (σ a)) *
    (∑ j, U 2 j * ∏ a, W 2 0 (σ a) j) ^ d) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun σ _ _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => zero_le_one)
        (pow_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg zero_le_one
          (Finset.prod_nonneg fun _ _ => wn 2 le_rfl _ _)) _)))
  rw [Finset.sum_image hin.injOn, Fin.sum_univ_two]
  norm_num [U, t, W, Fin.sum_univ_two, zero_pow (by omega : d ≠ 0)]

def lPath (q d : ℕ) (x : ℝ) (i : Fin q) : ℝ :=
  let r := d-1
  ∑ j, U q j * Zst (W q x) r r (row q x j) (row q x i) ^ ((d : ℝ) / r)

def rPath (q d : ℕ) (x : ℝ) (i : Fin q) : ℝ :=
  let r := d-1
  Zst (W q x) d d (U q) (U q) ^ ((d : ℝ)⁻¹) *
  Zst (W q x) r d (U q) (row q x i) ^ (((d : ℝ) * r) / ((r : ℝ) * d))

def lTri (q d : ℕ) (x : ℝ) : ℝ :=
  let r := d-1
  ∑ i, U q i * Zst (W q x) r r (row q x i) (row q x i) ^ ((d : ℝ) / (r + r))

def rTri (q d : ℕ) (x : ℝ) : ℝ :=
  let r := d-1
  let Z := Zst (W q x) d d (U q) (U q)
  Z ^ ((r : ℝ) / ((d : ℝ) * (r + r))) *
  Z ^ ((r : ℝ) / ((d : ℝ) * (r + r))) *
  Z ^ (((d : ℝ) * r * r) / ((d : ℝ) * d * (r + r)))

private lemma strictBinary {d : ℕ} (hd : 2 ≤ d) (i : Fin 2) :
    lPath 2 d 0 i < rPath 2 d 0 i := by
  let r := d - 1
  have hr : 0 < r := by omega
  obtain ⟨j,hij⟩ := other le_rfl i
  have h0 : lPath 2 d 0 i = 1 := by
    change ∑ k, U 2 k * Zst (W 2 0) r r (row 2 0 k) (row 2 0 i) ^ ((d : ℝ) / r) = 1
    rw [Finset.sum_eq_single j]
    · rw [z_binary hr, row_eq, off j i hij.symm]
      simp [U]
    · intro k _ hkj
      have : k = i := by omega
      rw [this, z_binary hr, row_eq, diag, zero_pow hr.ne',
        Real.zero_rpow (by positivity : (d : ℝ) / r ≠ 0), mul_zero]
    · simp
  rw [h0]
  unfold rPath
  dsimp only
  rw [z_binary (by omega : 0 < d), show U 2 i = 1 from rfl, one_pow, Real.one_rpow, mul_one]
  exact Real.one_lt_rpow (binary_den hd) (by positivity)

lemma path_gap {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (i : Fin q) : lPath q d x i < rPath q d x i := by
  obtain ⟨j,hij⟩ := other hq i
  have hC : ∀ k, 0 ≤ row q x i k := fun k => by rw [row_eq]; exact wn q hx i k
  have hj : 0 < row q x i j := by rw [row_eq, off i j hij]; exact one_pos
  rcases hx.eq_or_lt with he | hp
  · subst x
    by_cases hq' : q = 2
    · subst q; exact strictBinary hd i
    have hk : ∃ k : Fin q, k ≠ i ∧ k ≠ j := by
      by_contra! h
      have sub : (Finset.univ : Finset (Fin q)) ⊆ {i,j} := by
        intro k _
        by_cases hki : k = i
        · simp [hki]
        · simp [h k hki]
      have hle := Finset.card_le_card sub
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton] at hle
      omega
    obtain ⟨k, hki, hkj⟩ := hk
    exact path_two hd le_rfl hx1 _ hC hkj (by rw [row_eq, off i k hki.symm]; exact one_pos) hj
  exact path_two hd hx hx1 _ hC hij (by rw [row_eq, diag]; exact hp) hj

lemma tri_gap {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    lTri q d x < rTri q d x := by
  obtain ⟨j,hij⟩ := other hq ⟨0, by omega⟩
  exact triangle_aux (by omega : 1 ≤ q) (W q x) (symm q x) off (wn q hx)
    (fun i => by rw [diag]; exact hx1.le) hd hd le_rfl le_rfl (U q) (U q) (U q)
    (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos)
    (zpos hq hx) (zpos hq hx d d) (path_two hd hx hx1 (U q)
      (fun _ => zero_le_one) hij one_pos one_pos)

end PottsFields.PottsLocalFields.Stability
