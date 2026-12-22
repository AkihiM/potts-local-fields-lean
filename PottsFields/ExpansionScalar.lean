module

public import PottsFields.PottsLocalFields

@[expose] public noncomputable section

open scoped Matrix BigOperators Topology
open Filter

namespace PottsFields.PottsLocalFields.Expansion

open Finset

lemma csum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, ContinuousAt (f i) 0) : ContinuousAt (fun t => ∑ i ∈ s, f i t) 0 :=
  tendsto_finsetSum s h

section Scalar
variable {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)

def pairSum : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, f i * f j

def tripleSum : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ k ∈ (s.erase i).erase j, f i * f j * f k

lemma pair_insert {a : ι} (ha : a ∉ s) :
    pairSum (insert a s) f = pairSum s f + 2 * f a * ∑ i ∈ s, f i := by
  unfold pairSum
  rw [sum_insert ha, erase_insert ha, ← mul_sum]
  have h : ∀ i ∈ s, (∑ j ∈ (insert a s).erase i, f i * f j) =
      f i * f a + ∑ j ∈ s.erase i, f i * f j := by
    intro i hi
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm, sum_insert (by simp [ha])]
  rw [sum_congr rfl h, sum_add_distrib, ← sum_mul]
  ring

lemma triple_insert {a : ι} (ha : a ∉ s) :
    tripleSum (insert a s) f = tripleSum s f + 3 * f a * pairSum s f := by
  unfold tripleSum pairSum
  rw [sum_insert ha, erase_insert ha]
  have h : ∀ i ∈ s, (∑ j ∈ (insert a s).erase i,
      ∑ k ∈ ((insert a s).erase i).erase j, f i * f j * f k) =
      (∑ j ∈ s.erase i, ∑ k ∈ (s.erase i).erase j, f i * f j * f k) +
        2 * f a * ∑ j ∈ s.erase i, f i * f j := by
    intro i hi
    have hn : a ∉ s.erase i := by simp [ha]
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm, sum_insert hn, erase_insert hn]
    have h' : ∀ j ∈ s.erase i, (∑ k ∈ (insert a (s.erase i)).erase j, f i * f j * f k) =
        f i * f j * f a + ∑ k ∈ (s.erase i).erase j, f i * f j * f k := by
      intro j hj
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hn).symm, sum_insert (by simp [ha])]
    rw [sum_congr rfl h', sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
    ring
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum]
  simp_rw [mul_assoc (f a), ← mul_sum]
  ring

def crossSum (g : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, f i * g j

lemma cross_insert (g : ι → ℝ) {a : ι} (ha : a ∉ s) :
    crossSum (insert a s) f g = crossSum s f g + f a * (∑ i ∈ s, g i) + (∑ i ∈ s, f i) * g a := by
  unfold crossSum
  rw [sum_insert ha, erase_insert ha, ← mul_sum]
  have h : ∀ i ∈ s, (∑ j ∈ (insert a s).erase i, f i * g j) =
      f i * g a + ∑ j ∈ s.erase i, f i * g j := by
    intro i hi
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm, sum_insert (by simp [ha])]
  rw [sum_congr rfl h, sum_add_distrib, ← sum_mul]
  ring

lemma third_order (g : ℝ → ι → ℝ) (hg : ∀ i, ContinuousAt (fun t => g t i) 0) :
    ∃ E : ℝ → ℝ, ContinuousAt E 0 ∧ ∀ t : ℝ,
    (∏ i ∈ s, (1 + t * (f i + t * g t i))) = 1 + t * (∑ i ∈ s, f i)
      + t ^ 2 * ((∑ i ∈ s, g t i) + pairSum s f / 2)
      + t ^ 3 * (crossSum s f (g t) + tripleSum s f / 6)
      + t ^ 4 * E t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuousAt_const, fun t => by simp [pairSum, tripleSum, crossSum]⟩
  | @insert a s ha ih =>
    obtain ⟨E, hE, he⟩ := ih
    let A := fun t => (∑ i ∈ s, g t i) + pairSum s f / 2
    let B := fun t => crossSum s f (g t) + tripleSum s f / 6
    have hA : ContinuousAt A 0 := by
      exact (csum s (f := fun i t => g t i) fun i _ => hg i).add continuousAt_const
    have hB : ContinuousAt B 0 := by
      exact (csum s (f := fun i t => ∑ j ∈ s.erase i, f i * g t j) fun i _ =>
        csum (s.erase i) (f := fun j t => f i * g t j) fun j _ =>
        (continuousAt_const.mul (hg j))).add continuousAt_const
    refine ⟨fun t => (1 + t * (f a + t * g t a)) * E t +
      (f a + t * g t a) * B t + g t a * A t, ?_, ?_⟩
    · have hga := hg a
      fun_prop
    · intro t
      rw [prod_insert ha, he, pair_insert s f ha, triple_insert s f ha, cross_insert s f _ ha,
        sum_insert ha, sum_insert ha]
      dsimp [A, B]
      ring

end Scalar

/-- A one-sided comparison of the root suffices. -/
lemma root_upper {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    x ^ ((n : ℝ)⁻¹) ≤ 1 + (x - 1) / n := by
  have hy := Real.rpow_nonneg hx ((n : ℝ)⁻¹)
  have hh := one_add_mul_le_pow (by linarith : -2 ≤ x ^ ((n : ℝ)⁻¹) - 1) n
  rw [show 1 + (x ^ ((n : ℝ)⁻¹) - 1) = x ^ ((n : ℝ)⁻¹) by ring,
    Real.rpow_inv_natCast_pow hx hn.ne'] at hh
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < (n : ℝ))]
  linarith

end PottsFields.PottsLocalFields.Expansion
