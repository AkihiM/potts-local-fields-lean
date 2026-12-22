module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Matrix.Spectrum

/-! # Model and hypotheses of P1
Adapted from Huang, P2 Lean code (Apache-2.0). The two finite-sum
identities below make the edge factor well defined on unordered pairs. -/

@[expose] public noncomputable section

namespace PottsFields

namespace LoopGraph

lemma isHermitian_of_isSymm {q : ℕ} {W : Matrix (Fin q) (Fin q) ℝ} (hW : W.IsSymm) :
    W.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using hW.apply i j

end LoopGraph

/-- Edge weight extracted from a symmetric matrix `W` on an unordered pair `Sym2 V`. -/
def edgeWeight {V : Type*} {q : ℕ}
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (σ : V → Fin q) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => W (σ u) (σ v), fun u v => by simpa using hW.apply (σ v) (σ u)⟩

/-- Weighted homomorphism partition function `Z_p(G; W)` with common vertex activity vector `p`. -/
def partFunP {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (p : Fin q → ℝ) : ℝ := by
  classical
  exact ∑ σ : V → Fin q,
    (∏ v : V, p (σ v)) * (∏ e ∈ G.edgeFinset, edgeWeight W hW σ e)

/-- Unweighted-vertex partition function `Z(G; W) = Z_1(G; W)`. -/
def partFun {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) : ℝ :=
  partFunP G W hW (fun _ => 1)

/-- The bipartite double cover `G × K_2` on `V × Bool`. -/
def doubleCover {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj x y := G.Adj x.1 y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- The complete graph `K_n` on `Fin n`. -/
def completeGraph (n : ℕ) : SimpleGraph (Fin n) := ⊤

/-- The balanced complete bipartite graph `K_{d,d}` on `Fin d ⊕ Fin d`. -/
def completeBipartite (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) where
  Adj x y := x.isLeft ≠ y.isLeft
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Whether a connected component `c` of `G` is isomorphic to `K_{d,d}`. -/
def IsKddComponent {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (c : G.ConnectedComponent) : Prop :=
  Nonempty ((G.induce c.supp) ≃g completeBipartite d)

/-- Whether `G` is a disjoint union of copies of `K_{d,d}`. -/
def IsDisjointUnionOfKdd {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ c : G.ConnectedComponent, IsKddComponent G d c

open scoped Matrix BigOperators

namespace PottsLocalFields

/-- Weighted vertex partition function `Z_G(W, λ)` with vertex-dependent fields `lam`. -/
def partFunLoc {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (lam : V → Fin q → ℝ) : ℝ := by
  classical
  exact ∑ σ : V → Fin q,
    (∏ v : V, lam v (σ v)) * (∏ e ∈ G.edgeFinset, edgeWeight W hW σ e)

/-- Partition function `Z_{s,t}(B, C)` of `K_{s,t}` with `s` copies of `B` and `t` copies of `C`. -/
def Zst {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (s t : ℕ) (B C : Fin q → ℝ) : ℝ :=
  ∑ x : Fin s → Fin q, (∏ a : Fin s, B (x a)) * (∑ j : Fin q, C j * ∏ a : Fin s, W (x a) j) ^ t

/-- Updated field `B^{[i]}_j = B_j W_{ij}`. -/
def upd {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (B : Fin q → ℝ) (i : Fin q) : Fin q → ℝ :=
  fun j => B j * W i j

lemma Zst_eq_double_sum {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (s t : ℕ) (B C : Fin q → ℝ) :
    Zst W s t B C =
    ∑ x : Fin s → Fin q, ∑ y : Fin t → Fin q,
      (∏ a : Fin s, B (x a)) * (∏ b : Fin t, C (y b)) *
      (∏ a : Fin s, ∏ b : Fin t, W (x a) (y b)) := by
  unfold Zst
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (∑ j : Fin q, C j * ∏ a : Fin s, W (x a) j) ^ t =
        ∏ _ : Fin t, ∑ j : Fin q, C j * ∏ a : Fin s, W (x a) j
      by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  rw [Fintype.prod_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  ring

lemma Zst_symm {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (s t : ℕ) (B C : Fin q → ℝ) :
    Zst W s t B C = Zst W t s C B := by
  rw [Zst_eq_double_sum, Zst_eq_double_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have hprod : (∏ a : Fin s, ∏ b : Fin t, W (x a) (y b)) =
      ∏ b : Fin t, ∏ a : Fin s, W (y b) (x a) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun a _ =>
      hW.apply (y b) (x a)
  rw [hprod]; ring

/-- Biclique bound `B_G(W, λ)`. -/
def boundB {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (lam : V → Fin q → ℝ) : ℝ := by
  classical
  exact (∏ v ∈ Finset.univ.filter (fun v : V => G.degree v = 0), ∑ i : Fin q, lam v i) *
    (∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v =>
      (Zst W (G.degree v) (G.degree u) (lam u) (lam v)) ^
        (((G.degree u : ℝ) * (G.degree v : ℝ))⁻¹), fun u v => by
          dsimp
          rw [Zst_symm W hW, mul_comm]⟩ e)


namespace Stability
def W (q : ℕ) (x : ℝ) : Matrix (Fin q) (Fin q) ℝ := fun i j => if i = j then x else 1

lemma symm (q : ℕ) (x : ℝ) : (W q x).IsSymm := by
  ext i j
  simp [W, eq_comm]

def bad {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V =>
    ¬ IsKddComponent G d (G.connectedComponentMk v)).card

end Stability

end PottsLocalFields
end PottsFields

namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

open scoped Classical
variable {V : Type*} [Fintype V] {q : ℕ}

/-- Every connected component is either edgeless (an isolate) or a
complete bipartite graph with a constant field on each side. The side
sizes and the two fields can vary from one component to the next. -/
def BicliqueFields (G : SimpleGraph V) (p : V → Fin q → ℝ) : Prop :=
  ∀ c : G.ConnectedComponent,
    (∀ u v : c.supp, ¬ G.Adj u.val v.val) ∨
    ∃ (s t : ℕ) (_ : 0 < s) (_ : 0 < t) (e : (Fin s ⊕ Fin t) ≃ c.supp) (B C : Fin q → ℝ),
      (∀ x y, G.Adj (e x).val (e y).val ↔ x.isLeft ≠ y.isLeft) ∧
      (∀ i, p (e (.inl i)).val = B) ∧ (∀ j, p (e (.inr j)).val = C)

end PottsFields.PottsLocalFields


namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

variable {q : ℕ}

/-- Condition (i) of Theorem 5.1. -/
def PairCondition (W : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∀ i j, i ≠ j → W i i * W j j ≤ W i j ^ 2

/-- Condition (iii) of Theorem 5.1, with the triangle on Fin 3. -/
def CommonTriangle (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) : Prop :=
  ∀ p : Fin q → ℝ, (∀ i, 0 ≤ p i) →
    partFunLoc (completeGraph 3) W hW (fun _ => p) ≤
      boundB (completeGraph 3) W hW (fun _ => p)

/-- Condition (ii). The separate direct bound also works in arbitrary universes. -/
def AllFields (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin q → ℝ), (∀ v i, 0 ≤ p v i) →
    partFunLoc G W hW p ≤ boundB G W hW p

end PottsFields.PottsLocalFields


namespace PottsFields.PottsLocalFields

/-- Strict spectral signature (1, q-1, 0), counted with multiplicities. -/
def Signature {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) : Prop :=
  Fintype.card {i // 0 < (LoopGraph.isHermitian_of_isSymm hW).eigenvalues i} = 1 ∧
  Fintype.card {i // (LoopGraph.isHermitian_of_isSymm hW).eigenvalues i < 0} = q - 1

def TV {q : ℕ} (p r : Fin q → ℝ) : ℝ := (∑ i, |p i - r i|) / 2

def Admissible {V : Type*} {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (L : V → Fin q → ℝ) (ε τ : ℝ) : Prop :=
  (∀ i j, 0 < W i j) ∧ (∀ i j, |W i j - 1| < ε) ∧
  (∀ i j, ∑ k, W i k = ∑ k, W j k) ∧ Signature W hW ∧
  (∀ v i, 0 < L v i) ∧ (∀ v, ∑ i, L v i = 1) ∧ (∀ v w, TV (L v) (L w) < τ)

def HasTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ u v w, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u

def ThreeColourable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v

/-- Use the ambient reals for comparison, specifying rationality entry by entry. -/
def RationalEntry (x : ℝ) : Prop := ∃ r : ℚ, (r : ℝ) = x

def Counterexample {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ)
    (ε τ : ℝ) (rational : Prop) : Prop :=
  ∃ (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (L : V → Fin q → ℝ),
    Admissible W hW L ε τ ∧ boundB G W hW L < partFunLoc G W hW L ∧
    (rational → (∀ i j, RationalEntry (W i j)) ∧ (∀ v i, RationalEntry (L v i)))

end PottsFields.PottsLocalFields
