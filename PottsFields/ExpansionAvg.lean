module

public import PottsFields.ExpansionDefs

@[expose] public noncomputable section

open scoped Matrix BigOperators Topology
open Filter

namespace PottsFields.PottsLocalFields.Expansion

open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {q : ℕ} (L : V → Fin q → ℝ)

def avg (f : (V → Fin q) → ℝ) := ∑ σ : V → Fin q, (∏ v, L v (σ v)) * f σ

lemma avg_const (hL : ∀ u, ∑ i, L u i = 1) (r : ℝ) :
    avg L (fun _ => r) = r := by
  unfold avg
  rw [← sum_mul, ← Fintype.prod_sum]
  simp [hL]

lemma avg_mul (c : ℝ) (f : (V → Fin q) → ℝ) :
    avg L (fun σ => c * f σ) = c * avg L f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma avg_add (f g : (V → Fin q) → ℝ) :
    avg L (fun σ => f σ + g σ) = avg L f + avg L g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sum {ι : Type*} (s : Finset ι) (f : (V → Fin q) → ι → ℝ) :
    avg L (fun σ => ∑ i ∈ s, f σ i) = ∑ i ∈ s, avg L (fun σ => f σ i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

lemma avg_div (f : (V → Fin q) → ℝ) (c : ℝ) :
    avg L (fun σ => f σ / c) = avg L f / c := by
  simp only [avg, ← mul_div_assoc, sum_div]

section Update
variable (hL : ∀ u, ∑ i, L u i = 1)
include hL

/-- Resample one spin. The exchange is an involution preserving product weights. -/
lemma resample (u : V) (f : (V → Fin q) → ℝ) :
    avg L f = avg L (fun σ => ∑ i, L u i * f (Function.update σ u i)) := by
  let sw : ((V → Fin q) × Fin q) → ((V → Fin q) × Fin q) :=
    fun p => (Function.update p.1 u p.2, p.1 u)
  have hsw : Function.Involutive sw := by
    intro p
    simp [sw]
  let μ (σ : V → Fin q) := ∏ v, L v (σ v)
  calc
    avg L f = ∑ σ : V → Fin q, ∑ i, μ σ * L u i * f σ := by
      simp only [← sum_mul, ← mul_sum, hL, mul_one, μ, avg]
    _ = ∑ σ : V → Fin q, ∑ i, μ σ * (L u i * f (Function.update σ u i)) := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv hsw.toPerm _ _ ?_
      rintro ⟨σ, i⟩
      change μ σ * L u i * f σ =
        μ (Function.update σ u i) * (L u (σ u) *
          f (Function.update (Function.update σ u i) u (σ u)))
      rw [Function.update_idem, Function.update_eq_self]
      have h : (∏ v ∈ univ.erase u, L v (Function.update σ u i v)) =
          ∏ v ∈ univ.erase u, L v (σ v) := by
        refine prod_congr rfl fun v hv => ?_
        rw [Function.update_of_ne (mem_erase.mp hv).1]
      unfold μ
      rw [← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _ (fun v => L v (Function.update σ u i v)) (mem_univ u),
        h, Function.update_self]
      ring
    _ = _ := by simp only [avg, μ, mul_sum]

lemma two (u v : V) (huv : u ≠ v) (F : Fin q → Fin q → ℝ) :
    avg L (fun σ => F (σ u) (σ v)) = ∑ i, ∑ j, L u i * L v j * F i j := by
  rw [resample L hL u]
  simp only [Function.update_self, Function.update_of_ne huv.symm]
  rw [resample L hL v]
  simp only [Function.update_self, avg_const L hL]
  rw [sum_comm]
  simp only [mul_sum, mul_assoc, mul_left_comm]

lemma three (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (F : Fin q → Fin q → Fin q → ℝ) :
    avg L (fun σ => F (σ u) (σ v) (σ w)) =
      ∑ i, ∑ j, ∑ k, L u i * L v j * L w k * F i j k := by
  rw [resample L hL w]
  simp only [Function.update_self, Function.update_of_ne hwu.symm, Function.update_of_ne hvw]
  rw [two L hL u v huv (fun i j => ∑ k, L w k * F i j k)]
  simp only [mul_sum, mul_assoc]

variable {G : SimpleGraph V} {R : Matrix (Fin q) (Fin q) ℝ}
  (hc : ∀ u v, G.Adj u v → ∀ j, L v j ≠ 0 → ∑ i, L u i * R i j = 0)

include hc

lemma leaf {u v : V} (huv : G.Adj u v) (F : (V → Fin q) → ℝ)
    (hF : ∀ σ i, F (Function.update σ u i) = F σ) :
    avg L (fun σ => R (σ u) (σ v) * F σ) = 0 := by
  rw [resample L hL u]
  simp only [Function.update_self, Function.update_of_ne huv.ne.symm, hF,
    ← mul_assoc, ← sum_mul]
  unfold avg
  refine sum_eq_zero fun σ _ => ?_
  dsimp only
  by_cases h : L v (σ v) = 0
  · rw [prod_eq_zero (mem_univ v) h, zero_mul]
  · rw [hc u v huv (σ v) h, zero_mul, mul_zero]

end Update

end PottsFields.PottsLocalFields.Expansion
