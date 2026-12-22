module

public import PottsFields.Scaling
public import PottsFields.Inertia
public import PottsFields.ExpansionDefs

@[expose] public noncomputable section
open scoped Matrix BigOperators Topology
open Filter
namespace PottsFields.PottsLocalFields

namespace RationalEntry

lemma of_rat (r : ℚ) : RationalEntry (r : ℝ) := ⟨r, rfl⟩
lemma zero : RationalEntry 0 := ⟨0, by simp⟩
lemma one : RationalEntry 1 := ⟨1, by simp⟩
lemma nat (n : ℕ) : RationalEntry (n : ℝ) := ⟨n, by simp⟩
variable {x y : ℝ}
lemma add : RationalEntry x → RationalEntry y → RationalEntry (x + y) := by
  rintro ⟨r,rfl⟩ ⟨s,rfl⟩; exact ⟨r+s, by simp⟩
lemma sub : RationalEntry x → RationalEntry y → RationalEntry (x - y) := by
  rintro ⟨r,rfl⟩ ⟨s,rfl⟩; exact ⟨r-s, by simp⟩
lemma mul : RationalEntry x → RationalEntry y → RationalEntry (x * y) := by
  rintro ⟨r,rfl⟩ ⟨s,rfl⟩; exact ⟨r*s, by simp⟩
lemma div : RationalEntry x → RationalEntry y → RationalEntry (x / y) := by
  rintro ⟨r,rfl⟩ ⟨s,rfl⟩; exact ⟨r/s, by simp⟩
lemma pow (h : RationalEntry x) (n : ℕ) : RationalEntry (x^n) := by
  obtain ⟨r,rfl⟩ := h; exact ⟨r^n, by simp⟩
lemma sum {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : ∀ i, RationalEntry (f i)) :
    RationalEntry (∑ i, f i) := by
  choose r hr using h
  exact ⟨∑ i, r i, by simp [hr]⟩

lemma small {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), P x) :
    ∃ x : ℝ, 0 < x ∧ RationalEntry x ∧ P x := by
  obtain ⟨b, hb, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨r, hr, hrb⟩ := exists_rat_btwn hb
  exact ⟨r, hr, of_rat _, hs ⟨hr, hrb⟩⟩

end RationalEntry

namespace Perturb
open RationalEntry
variable {q : ℕ} {V : Type*} [Fintype V]

lemma rational_kernel (R : Matrix (Fin q) (Fin q) ℝ) (hr : ∀ i j, RationalEntry (R i j))
    (t : ℝ) (ht : RationalEntry t) (i j : Fin q) : RationalEntry (kernel R t i j) := by
  have ha (k : Fin q) : RationalEntry (avg R k) := (sum (hr k)).div (nat q)
  exact (one.add (ht.mul (((hr i j).sub (ha i)).sub (ha j)))).sub
    ((ht.pow 2).mul (by split <;> [exact one; exact zero]))

lemma continuous_loc (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (L : ℝ → V → Fin q → ℝ) (hl : ∀ v i, ContinuousAt (fun t => L t v i) 0) :
    ContinuousAt (fun t => partFunLoc G W hW (L t)) 0 := by
  unfold partFunLoc
  exact tendsto_finsetSum _ fun σ _ =>
    (tendsto_finsetProd _ fun v _ => (hl v (σ v)).tendsto).mul tendsto_const_nhds

lemma continuous_bound (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (L : ℝ → V → Fin q → ℝ) (hl : ∀ v i, ContinuousAt (fun t => L t v i) 0) :
    ContinuousAt (fun t => boundB G W hW (L t)) 0 := by
  classical
  unfold boundB
  refine Tendsto.mul (tendsto_finsetProd _ fun v _ => tendsto_finsetSum _
    fun i _ => (hl v i).tendsto) (tendsto_finsetProd _ fun e _ => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk, Zst]
    exact Tendsto.rpow_const (tendsto_finsetSum _ fun x _ =>
      (tendsto_finsetProd _ fun j _ => (hl u (x j)).tendsto).mul
        ((tendsto_finsetSum _ fun i _ =>
          (hl v i).tendsto.mul tendsto_const_nhds).pow _)) (.inr (by positivity))

def normField (M : V → Fin q → ℝ) (v : V) (i : Fin q) := M v i / ∑ j, M v j

omit [Fintype V] in
lemma norm_sum (M : V → Fin q → ℝ) {v : V} (h : 0 < ∑ j, M v j) :
    ∑ i, normField M v i = 1 := by
  unfold normField
  rw [← Finset.sum_div, div_self h.ne']

omit [Fintype V] in
lemma tv_cont {L : ℝ → V → Fin q → ℝ} (h : ∀ v i, ContinuousAt (fun t => L t v i) 0)
    (v w : V) : ContinuousAt (fun t => TV (L t v) (L t w)) 0 := by
  unfold TV
  exact Tendsto.div_const (tendsto_finsetSum _ fun i _ =>
    ((h v i).tendsto.sub (h w i).tendsto).abs) _

lemma transfer (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (hw : ∀ i j, 0 < W i j) (M : V → Fin q → ℝ) (hm : ∀ v i, 0 ≤ M v i)
    (hs : ∀ v, 0 < ∑ i, M v i) (h : boundB G W hW M < partFunLoc G W hW M) :
    boundB G W hW (normField M) < partFunLoc G W hW (normField M) := by
  let a (v : V) := (∑ i, M v i)⁻¹
  have ha (v : V) : 0 < a v := inv_pos.mpr (hs v)
  rw [show normField M = fun v i => a v * M v i from by ext; simp [normField, a, div_eq_inv_mul],
    loc_scalar, bound_scalar G W hW (fun i j => (hw i j).le) M hm a ha]
  exact mul_lt_mul_of_pos_left h (Finset.prod_pos fun v _ => ha v)

end Perturb
end PottsFields.PottsLocalFields
