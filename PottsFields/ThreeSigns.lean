module

public import PottsFields.PottsLocalFields

@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

/-! Sign expansion. The average of an edge character is nonnegative,
as squaring its sum multiplies it by the group order. -/

open scoped Classical
variable {V E : Type*} [Fintype V]

def signB (b : Bool) : ℝ := if b then -1 else 1

def flipEquiv (t : V → Bool) : (V → Bool) ≃ (V → Bool) where
  toFun s v := Bool.xor (s v) (t v)
  invFun s v := Bool.xor (s v) (t v)
  left_inv s := by funext v; simp
  right_inv s := by funext v; simp

private lemma character_nonneg (T : Finset E) (f g : E → V) :
    0 ≤ ∑ σ : V → Bool, ∏ e ∈ T, signB (σ (f e)) * signB (σ (g e)) := by
  classical
  let χ := fun (σ : V → Bool) => ∏ e ∈ T, signB (σ (f e)) * signB (σ (g e))
  change 0 ≤ ∑ σ, χ σ
  have hm : ∀ σ τ, χ (flipEquiv τ σ) = χ σ * χ τ := by
    have h : ∀ x y, signB (Bool.xor x y) = signB x * signB y := by
      intro x y
      cases x <;> cases y <;> norm_num [signB]
    intro σ τ
    unfold χ
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [flipEquiv, Equiv.coe_fn_mk, h]
    ring
  have hi : (∑ σ, χ σ) ^ 2 = (Fintype.card (V → Bool) : ℝ) * ∑ σ, χ σ := by
    rw [sq, Finset.mul_sum]
    have he : ∀ τ, (∑ σ, χ σ) * χ τ = ∑ σ, χ σ := by
      intro τ
      rw [Finset.sum_mul]
      simp_rw [← hm]
      exact Equiv.sum_comp (flipEquiv τ) χ
    simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact nonneg_of_mul_nonneg_right (hi ▸ sq_nonneg (∑ σ, χ σ)) (by positivity)

lemma spin_sum_comparison (S : Finset E) (f g : E → V) (A B : E → ℝ)
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ e, 0 ≤ B e) :
    (∑ σ : V → Bool, ∏ e ∈ S, (-(B e * (signB (σ (f e)) * signB (σ (g e)))) + A e)) ≤
    (∑ σ : V → Bool, ∏ e ∈ S, (B e * (signB (σ (f e)) * signB (σ (g e))) + A e)) := by
  classical
  simp_rw [Finset.prod_add]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := S.powerset)]
  refine Finset.sum_le_sum fun T _ => ?_
  simp_rw [Finset.prod_neg, ← Finset.sum_mul, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun e _ => hA e)
  have hn : 0 ≤ ∑ σ : V → Bool, ∏ e ∈ T,
      B e * (signB (σ (f e)) * signB (σ (g e))) := by
    simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
    have h := character_nonneg T f g
    simp_rw [Finset.prod_mul_distrib] at h
    exact mul_nonneg (Finset.prod_nonneg fun e _ => hB e) h
  exact mul_le_of_le_one_left hn ((le_abs_self _).trans (by simp))

end PottsFields.PottsLocalFields
