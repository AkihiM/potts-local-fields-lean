module

public import PottsFields.Regular
public import PottsFields.PottsLocalFields

@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

variable {q : ℕ}

lemma weighted_tri (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (p : Fin q → ℝ) :
    partFunLoc (completeGraph 3) W hW (fun _ => p) =
    ∑ i, p i * ∑ j, p j * ∑ k, p k * (W i j * W i k * W j k) := by
  classical
  let e : Fin q × Fin q × Fin q ≃ (Fin 3 → Fin q) :=
    { toFun := fun x => ![x.1,x.2.1,x.2.2]
      invFun := fun f => (f 0, f 1, f 2)
      left_inv := fun _ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  have he : (completeGraph 3).edgeFinset = {s(0,1),s(0,2),s(1,2)} := by
    ext t
    induction t using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change i ≠ j ↔ _
      fin_cases i <;> fin_cases j <;> simp
  unfold partFunLoc
  trans ∑ σ : Fin 3 → Fin q, (∏ v, p (σ v)) * ∏ t ∈ (completeGraph 3).edgeFinset, edgeWeight W hW σ t
  · refine Finset.sum_congr (by ext; simp) fun _ _ => congrArg₂ (· * ·) rfl ?_
    exact Finset.prod_congr (by ext; simp) (fun _ _ => rfl)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he, Finset.prod_insert (by simp), Finset.prod_pair (by simp),
    Fin.prod_univ_three]
  change p i * p j * p k * (W i j * (W i k * W j k)) = _
  ring

lemma weighted_square (W : Matrix (Fin q) (Fin q) ℝ) (p : Fin q → ℝ) :
    Zst W 2 2 p p = ∑ i, p i * ∑ j, p j * (∑ k, p k * (W i k * W j k)) ^ 2 := by
  classical
  let e : Fin q × Fin q ≃ (Fin 2 → Fin q) :=
    { toFun := fun x => ![x.1,x.2]
      invFun := fun f => (f 0, f 1)
      left_inv := fun _ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  unfold Zst
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.prod_univ_two, mul_assoc]
  rfl

private lemma strict_cycle (a b c : ℝ) (h : c ^ 2 < a * b) :
    (a ^ 4 + b ^ 4 + 4 * (a ^ 2 + a * b + b ^ 2) * c ^ 2 + 2 * c ^ 4) ^ 3 <
      (a ^ 3 + b ^ 3 + 3 * (a + b) * c ^ 2) ^ 4 := by
  let u := a * b - c ^ 2
  let x := (a - b) ^ 2 + 4 * c ^ 2
  have hu : 0 < u := sub_pos.mpr h
  have hx : 0 ≤ x := by unfold x; positivity
  rw [← sub_pos, show
      (a ^ 3 + b ^ 3 + 3 * (a + b) * c ^ 2) ^ 4 -
      (a ^ 4 + b ^ 4 + 4 * (a ^ 2 + a * b + b ^ 2) * c ^ 2 + 2 * c ^ 4) ^ 3 =
      8 * u ^ 6 + 24 * u ^ 5 * x + 21 * u ^ 4 * x ^ 2 + 4 * u ^ 3 * x ^ 3 by
        unfold u x; ring]
  positivity

/-- Necessity is dimension-free. We use a two-colour indicator field and
a polynomial certificate for the strict trace-power comparison. -/
theorem pairCondition_of_triangle (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (hWn : ∀ i j, 0 ≤ W i j) (ht : CommonTriangle W hW) : PairCondition W := by
  classical
  intro i j _
  by_contra! h
  let p : Fin q → ℝ := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
  have hp : ∀ k, 0 ≤ p k := by intro k; unfold p; split_ifs <;> norm_num
  have hor : ∀ f : Fin q → ℝ, (∑ k, p k * f k) = f i + f j := by
    intro f
    simp [p, add_mul, Finset.sum_add_distrib, ite_mul]
  have hc := ht p hp
  rw [boundB_regular (completeGraph 3) (by decide) (isRegularOfDegree_completeGraph 2)
    W hW hWn p hp, Fintype.card_fin] at hc
  have hfour : partFunLoc (completeGraph 3) W hW (fun _ => p) ^ 4 ≤ (Zst W 2 2 p p) ^ 3 := by
    refine (pow_le_pow_left₀ (show 0 ≤ partFunLoc (completeGraph 3) W hW (fun _ => p) from
      partFunP_nonneg (completeGraph 3) W hW p hWn hp) hc 4).trans_eq ?_
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (Zst_nonneg W 2 2 p p hWn hp hp),
        ← Real.rpow_natCast _ 3]
    congr 1
    norm_num
  have ht3 : partFunLoc (completeGraph 3) W hW (fun _ => p) =
      W i i ^ 3 + W j j ^ 3 + 3 * (W i i + W j j) * W i j ^ 2 := by
    rw [weighted_tri]
    simp_rw [hor, hW.apply i j]
    ring
  have ht4 : Zst W 2 2 p p =
      W i i ^ 4 + W j j ^ 4 + 4 * (W i i ^ 2 + W i i * W j j + W j j ^ 2) * W i j ^ 2 +
      2 * W i j ^ 4 := by
    rw [weighted_square]
    simp_rw [hor, hW.apply i j]
    ring
  exact (strict_cycle _ _ _ h).not_ge (by rw [← ht3, ← ht4]; exact hfour)

end PottsFields.PottsLocalFields
