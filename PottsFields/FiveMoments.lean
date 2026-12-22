module

public import PottsFields.Perturb

@[expose] public noncomputable section
open scoped Matrix BigOperators Topology
open Filter
namespace PottsFields.PottsLocalFields.Five

open Expansion
set_option maxHeartbeats 1100000

/- Three second-moment entries of the probability law of a planar vector. -/
abbrev Block := ℝ × ℝ × ℝ

def times (c : ℝ) (A : Block) : Block := (c*A.1, c*A.2.1, c*A.2.2)
def moment {q : ℕ} (x y p : Fin q → ℝ) : Block :=
  (∑ i, p i*x i*x i, ∑ i, p i*x i*y i, ∑ i, p i*y i*y i)
def cyc (A B C : Block) : ℝ := -(
  A.1 * B.1 * C.1 + A.1 * B.2.1 * C.2.1 +
  A.2.1 * B.2.1 * C.1 + A.2.1 * B.2.2 * C.2.1 +
  A.2.1 * B.1 * C.2.1 + A.2.1 * B.2.1 * C.2.2 +
  A.2.2 * B.2.1 * C.2.1 + A.2.2 * B.2.2 * C.2.2)

lemma cyc_times (a b c : ℝ) (A B C : Block) :
    cyc (times a A) (times b B) (times c C) = a*b*c * cyc A B C := by
  simp only [cyc,times]
  ring

def negGram {q : ℕ} (x y : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j => -(x i*x j + y i*y j)
lemma negGram_symm {q : ℕ} (x y : Fin q → ℝ) : (negGram x y).IsSymm := by
  ext i j
  simp [negGram, mul_comm]

lemma negGram_form {q : ℕ} (x y z : Fin q → ℝ) :
    dotProduct z ((negGram x y).mulVec z) ≤ 0 := by
  have h : dotProduct z ((negGram x y).mulVec z) =
      -((∑ i, z i * x i)^2 + (∑ i, z i * y i)^2) := by
    simp only [Matrix.mulVec, dotProduct, negGram, neg_mul, add_mul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, mul_neg, mul_add]
    simp_rw [← mul_assoc, ← Finset.sum_mul, sq, mul_comm (x _) (z _), mul_comm (y _) (z _)]
  rw [h]
  exact neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma moment_tri {q : ℕ} (x y p r s : Fin q → ℝ) :
    tri (negGram x y) p r s = cyc (moment x y p) (moment x y r) (moment x y s) := by
  have triple (a b c : Fin q → ℝ) : (∑ i, a i) * (∑ j, b j) * (∑ k, c k) =
      ∑ i, ∑ j, ∑ k, a i * b j * c k := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [cyc, moment, triple, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, tri]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  unfold negGram
  ring

inductive Role where
  | left | right | rest
  deriving DecidableEq
open Role

/-- a=(2,0), b=(-1,2), c=(a+b)/2. The common scale is δ=t². -/
def X (t : ℝ) : Fin 5 → ℝ := ![2, -1, t^2/2, -2*t^4, t^4]
def Y (t : ℝ) : Fin 5 → ℝ := ![0, 2, t^2, 0, -2*t^4]
def A (t : ℝ) : Fin 5 → ℝ := ![t^4/(1+t^4),0,0,1/(1+t^4),0]
def B (t : ℝ) : Fin 5 → ℝ := ![0,t^4/(1+t^4),0,0,1/(1+t^4)]
def C (t : ℝ) : Fin 5 → ℝ := ![0,0,t^2/(1+t^2),1/2/(1+t^2),1/2/(1+t^2)]
def law (t : ℝ) : Role → Fin 5 → ℝ
  | left => fun i => t * A t i + (1-t)*C t i
  | right => fun i => t * B t i + (1-t)*C t i
  | rest => C t

lemma law_prop (t : ℝ) (r : Role) :
    (∑ i, law t r i) = 1 ∧ (∑ i, law t r i * X t i) = 0 ∧
    (∑ i, law t r i * Y t i) = 0 := by
  have ht : 0 < 1+t^2 := by positivity
  have ht' : 0 < 1+t^4 := by positivity
  cases r <;> norm_num [law, A, B, C, X, Y, Fin.sum_univ_succ] <;>
    (constructor <;> first | constructor <;> field_simp <;> ring | field_simp; ring)

lemma law_nn {t : ℝ} (ht : 0 < t) (hl : t < 1) (r : Role) (i : Fin 5) : 0 ≤ law t r i := by
  have h : 0 < 1 - t := sub_pos.mpr hl
  cases r <;> fin_cases i <;> norm_num [law,A,B,C] <;> positivity

lemma law_cont (r : Role) (i : Fin 5) : ContinuousAt (fun t => law t r i) 0 := by
  cases r <;> fin_cases i <;> simp [law,A,B,C] <;> fun_prop (disch := norm_num)

lemma law_zero (r : Role) : law 0 r = C 0 := by cases r <;> ext <;> simp [law]

lemma centered (t : ℝ) (r : Role) (j : Fin 5) :
    ∑ i, law t r i * negGram (X t) (Y t) i j = 0 := by
  obtain ⟨_, hx, hy⟩ := law_prop t r
  simp only [negGram, mul_neg, mul_add, ← mul_assoc, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hx, hy, zero_mul, zero_add, neg_zero]

/-- Remove a power t^5 at either endpoint and a power t^6 elsewhere. -/
def exponent : Role → ℕ
  | left | right => 5
  | rest => 6

def base (t : ℝ) : Block :=
  ((1/4 + 5/2*t^2)/(1+t^2), (1/2-t^2)/(1+t^2), (1+2*t^2)/(1+t^2))

def shape (t : ℝ) : Role → Block
  | left  => (4,0,0) + times (t*(1-t)) (base t)
  | right => (1,-2,4) + times (t*(1-t)) (base t)
  | rest => base t

lemma shape_eq (t : ℝ) (r : Role) :
    moment (X t) (Y t) (law t r) = times (t ^ exponent r) (shape t r) := by
  have ht : 0 < 1+t^2 := by positivity
  have ht' : 0 < 1+t^4 := by positivity
  cases r <;> ext <;>
    norm_num [moment, X, Y, law, A, B, C, Fin.sum_univ_succ, times, exponent, shape, base] <;>
    field_simp <;> ring

lemma cont_shape (r : Role) : ContinuousAt (fun t => shape t r) 0 := by
  cases r <;> simp only [shape, times, base] <;> fun_prop (disch := norm_num)

lemma cont_cyc (r s k : Role) : ContinuousAt (fun t => cyc (shape t r) (shape t s) (shape t k)) 0 := by
  have hr := cont_shape r
  have hs := cont_shape s
  have hk := cont_shape k
  unfold cyc
  fun_prop

end PottsFields.PottsLocalFields.Five
