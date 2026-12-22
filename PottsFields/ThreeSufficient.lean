module

public import PottsFields.ThreeCover
public import PottsFields.ThreeNecessary
public import PottsFields.ThreeGauge

@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

variable {V : Type*} [Fintype V] {q : ℕ}

private lemma smallMinors (hq : q ≤ 2) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (hc : PairCondition W) : SignedMinors W := by
  refine ⟨(· ≤ ·), le_total, ?_⟩
  intro i j k l hij hkl
  rcases hij.eq_or_lt with rfl|hij
  · exact (mul_comm _ _).le
  rcases hkl.eq_or_lt with rfl|hkl
  · exact le_rfl
  have hi : k = i := by omega
  have hj : l = j := by omega
  rw [hi, hj, hW.apply i j, ← sq]
  exact hc i j hij.ne

private lemma middleMinors (W : Matrix (Fin 3) (Fin 3) ℝ)
    (hWn : ∀ i j, 0 ≤ W i j) (hc : PairCondition W)
    (hoff : ∀ i j, i ≠ j → W i j = 1)
    (m : Fin 3) (hm : 1 < W m m) : SignedMinors W := by
  obtain ⟨a,b,ha,hb,hab,hall⟩ : ∃ a b : Fin 3, a ≠ m ∧ m ≠ b ∧ a ≠ b ∧
      ∀ i : Fin 3, i = a ∨ i = m ∨ i = b := by
    fin_cases m
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  have pair : ∀ i j, i ≠ j → W i i * W j j ≤ 1 := fun i j h => by
    simpa [hoff _ _ h] using hc i j h
  have da : W a a ≤ 1 := (le_mul_of_one_le_right (hWn a a) hm.le).trans (pair a m ha)
  have db : W b b ≤ 1 := (le_mul_of_one_le_left (hWn b b) hm.le).trans (pair m b hb)
  let R : Fin 3 → Fin 3 → Prop := fun i j =>
    i = j ∨ i = a ∧ j = m ∨ i = a ∧ j = b ∨ i = m ∧ j = b
  refine ⟨R, ?_, ?_⟩
  · intro i j
    rcases hall i with rfl|rfl|rfl <;> rcases hall j with rfl|rfl|rfl <;> simp [R]
  · intro i j k l hij hkl
    rcases hij with rfl|hij
    · exact (mul_comm _ _).le
    rcases hkl with rfl|hkl
    · exact le_rfl
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases hkl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [hoff _ _ ha, hoff _ _ ha.symm, hoff _ _ hb, hoff _ _ hb.symm,
        hoff _ _ hab, hoff _ _ hab.symm, one_mul, mul_one] <;>
      first | exact pair _ _ ha | exact pair _ _ hab | exact pair _ _ hb |
        exact da | exact db | exact hm.le

private lemma existsGauge (W : Matrix (Fin 3) (Fin 3) ℝ)
    (hW : W.IsSymm) (hoff : ∀ i j, i ≠ j → 0 < W i j) :
    ∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧ ∀ i j, i ≠ j → W i j = a i * a j := by
  have hp := hoff 0 1 (by decide)
  have hr := hoff 0 2 (by decide)
  have ht := hoff 1 2 (by decide)
  let y := Real.sqrt (W 0 1 * W 0 2 / W 1 2)
  have hy : 0 < y := by unfold y; positivity
  have hsq : y ^ 2 = W 0 1 * W 0 2 / W 1 2 := Real.sq_sqrt (by positivity)
  let a : Fin 3 → ℝ := ![y, W 0 1 / y, W 0 2 / y]
  refine ⟨a, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [a] <;> positivity
  · have h01 : W 0 1 = a 0 * a 1 := by
      change W 0 1 = y * (W 0 1 / y)
      field_simp
    have h02 : W 0 2 = a 0 * a 2 := by
      change W 0 2 = y * (W 0 2 / y)
      field_simp
    have h12 : W 1 2 = a 1 * a 2 := by
      change W 1 2 = W 0 1 / y * (W 0 2 / y)
      rw [div_mul_div_comm, ← sq, hsq]
      field_simp
    have hs : ∀ {i j}, W i j = a i * a j → W j i = a j * a i := by
      intro i j he
      rw [hW.apply i j, he, mul_comm]
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | exact h01 | exact h02 | exact h12 | exact hs h01 | exact hs h02 | exact hs h12

private lemma threePositive (G : SimpleGraph V) (W : Matrix (Fin 3) (Fin 3) ℝ)
    (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j) (hc : PairCondition W)
    (hoff : ∀ i j, i ≠ j → 0 < W i j)
    (p : V → Fin 3 → ℝ) (hp : ∀ v i, 0 ≤ p v i) :
    partFunLoc G W hW p ≤ boundB G W hW p := by
  classical
  obtain ⟨a,ha,he⟩ := existsGauge W hW hoff
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => W i j / (a i * a j)
  have hM : M.IsSymm := by
    ext i j
    change W j i / (a j * a i) = W i j / (a i * a j)
    rw [hW.apply i j, mul_comm]
  have hn : ∀ i j, 0 ≤ M i j := fun i j => div_nonneg (hWn _ _) (mul_nonneg (ha i).le (ha j).le)
  have ho : ∀ i j, i ≠ j → M i j = 1 := fun i j h => by
    simp only [M, he _ _ h, div_self (mul_pos (ha i) (ha j)).ne']
  have hc' : PairCondition M := by
    intro i j h
    rw [ho i j h, one_pow]
    change W i i / _ * (W j j / _) ≤ 1
    rw [div_mul_div_comm, div_le_one (mul_pos (mul_pos (ha i) (ha i)) (mul_pos (ha j) (ha j)))]
    exact (hc i j h).trans_eq (by rw [he i j h]; ring)
  have ha' : ∀ i j, W i j = a i * a j * M i j := fun i j => by
    simp only [M]
    exact (mul_div_cancel₀ _ (mul_pos (ha i) (ha j)).ne').symm
  rw [partFunLoc_scale_diag G M W hM hW a ha', boundB_scale_diag G M W hM hW a ha']
  have hp' : ∀ v i, 0 ≤ a i ^ G.degree v * p v i :=
    fun v i => mul_nonneg (pow_nonneg (ha i).le _) (hp v i)
  by_cases hd : ∀ i, M i i ≤ 1
  · exact potts_local_fields_bound (by decide) M hM ho (fun i => hn i i) hd _ G rfl _ hp'
  push Not at hd
  obtain ⟨m,hm⟩ := hd
  exact bound_of_signedMinors G M hM hn (middleMinors M hn hc' ho m hm) _ hp'

open Filter Topology

private lemma threeNonnegative (G : SimpleGraph V) (W : Matrix (Fin 3) (Fin 3) ℝ)
    (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j) (hc : PairCondition W)
    (p : V → Fin 3 → ℝ) (hp : ∀ v i, 0 ≤ p v i) :
    partFunLoc G W hW p ≤ boundB G W hW p := by
  classical
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t i j => W i j + if i = j then 0 else t
  have hM : ∀ t, (M t).IsSymm := by
    intro t
    ext i j
    change W j i + (if j = i then 0 else t) = W i j + (if i = j then 0 else t)
    simp only [hW.apply i j, eq_comm (a := j) (b := i)]
  have hm : ∀ i j, Continuous (fun t => M t i j) := by
    intro i j
    unfold M
    split_ifs <;> fun_prop
  have hl : Continuous (fun t => partFunLoc G (M t) (hM t) p) := by
    unfold partFunLoc
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
    refine continuous_finsetProd _ fun e _ => ?_
    induction e using Sym2.ind with | _ i j => exact hm _ _
  have hr : Continuous (fun t => boundB G (M t) (hM t) p) := by
    unfold boundB
    refine continuous_const.mul (continuous_finsetProd _ fun e _ => ?_)
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk]
      apply Continuous.rpow_const _ (fun _ => Or.inr (by positivity))
      unfold Zst
      refine continuous_finsetSum _ fun x _ => continuous_const.mul (Continuous.pow ?_ _)
      exact continuous_finsetSum _ fun k _ =>
        continuous_const.mul (continuous_finsetProd _ fun l _ => hm _ _)
  have hlr : partFunLoc G (M 0) (hM 0) p ≤ boundB G (M 0) (hM 0) p := by
    refine le_of_tendsto_of_tendsto (hl.continuousWithinAt (s := Set.Ioi 0) (x := 0))
      (hr.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    refine threePositive G (M t) (hM t) ?_ ?_ ?_ p hp
    · intro i j; unfold M; split_ifs <;> exact add_nonneg (hWn _ _) (by positivity)
    · intro i j h
      simp [M, h]
      exact (hc i j h).trans (pow_le_pow_left₀ (hWn i j) (le_add_of_nonneg_right ht.le) _)
    · intro i j h
      simp only [M, ite_eq_right h]
      exact add_pos_of_nonneg_of_pos (hWn _ _) ht
  have he : M 0 = W := by ext i j; simp [M]
  convert hlr using 2 <;> simp [he]

theorem bound_of_pairCondition (G : SimpleGraph V) (hq : q ≤ 3) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j) (hc : PairCondition W)
    (p : V → Fin q → ℝ) (hp : ∀ v i, 0 ≤ p v i) :
    partFunLoc G W hW p ≤ boundB G W hW p := by
  by_cases h : q ≤ 2
  · exact bound_of_signedMinors G W hW hWn (smallMinors h W hW hc) _ hp
  have : q = 3 := by omega
  subst q
  exact threeNonnegative G W hW hWn hc p hp

end PottsFields.PottsLocalFields
