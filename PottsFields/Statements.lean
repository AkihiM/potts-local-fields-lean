module
public import PottsFields.Model

/-! # The mathematical claims of X. Huang, DOI 10.5281/zenodo.25163210
Only the model is imported here. The library root proves precisely these propositions.
The graph type can be empty except where the normalization divides by its size. -/

@[expose] public noncomputable section
namespace PottsFields.Claims
open PottsLocalFields

/-- Theorem 1.1, including zero activities, arbitrary isolated vertices and the empty graph. -/
def LocalBound : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {q : ℕ}
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm),
    (∀ i j, i ≠ j → W i j = 1) → (∀ i, 0 ≤ W i i) → (∀ i, W i i ≤ 1) →
    ∀ L : V → Fin q → ℝ, (∀ v i, 0 ≤ L v i) → partFunLoc G W hW L ≤ boundB G W hW L

/-- The stated equality cases, even for general symmetric nonnegative interactions. -/
def Equality : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {q : ℕ}
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm), (∀ i j, 0 ≤ W i j) →
    ∀ L : V → Fin q → ℝ, (∀ v i, 0 ≤ L v i) → BicliqueFields G L →
      partFunLoc G W hW L = boundB G W hW L

def Regular : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] {q d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj], 1 ≤ d → G.IsRegularOfDegree d → 1 ≤ q →
    ∀ (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm),
    (∀ i j, i ≠ j → W i j = 1) → (∀ i, 0 ≤ W i i) → (∀ i, W i i ≤ 1) →
    ∀ p : Fin q → ℝ, (∀ i, 0 ≤ p i) →
      partFunP G W hW p ^ ((Fintype.card V : ℝ)⁻¹) ≤
      partFunP (completeBipartite d) W hW p ^ (((2 * d : ℕ) : ℝ)⁻¹)

/-- Lemma 2.1. -/
def Path : Prop :=
  ∀ {q : ℕ} (W : Matrix (Fin q) (Fin q) ℝ), W.IsSymm → (∀ i j, 0 ≤ W i j) →
    ∀ {a l h : ℕ}, 1 ≤ l → l ≤ a → 2 ≤ h →
    ∀ A B C : Fin q → ℝ, (∀ i, 0 ≤ A i) → (∀ i, 0 ≤ B i) → (∀ i, 0 ≤ C i) →
    ∑ i, A i * Zst W l (h - 1) (upd W B i) C ^ ((a : ℝ) / l) ≤
      Zst W h a A B ^ ((h : ℝ)⁻¹) *
      Zst W l h B C ^ (((a : ℝ) * (h - 1 : ℕ)) / ((l : ℝ) * h))

/-- Lemma 3.1. -/
def Triangle : Prop :=
  ∀ {q : ℕ}, 1 ≤ q → ∀ W : Matrix (Fin q) (Fin q) ℝ, W.IsSymm →
    (∀ i j, i ≠ j → W i j = 1) → (∀ i, 0 ≤ W i i) → (∀ i, W i i ≤ 1) →
    ∀ {a b c : ℕ}, 2 ≤ b → 2 ≤ c → b ≤ a → c ≤ a →
    ∀ A B C : Fin q → ℝ, (∀ i, 0 ≤ A i) → (∀ i, 0 ≤ B i) → (∀ i, 0 ≤ C i) →
    let r := b - 1
    let s := c - 1
    ∑ i, A i * Zst W s r (upd W B i) (upd W C i) ^ ((a : ℝ) / (r + s)) ≤
      Zst W b a A B ^ ((s : ℝ) / ((b : ℝ) * (r + s))) *
      Zst W c a A C ^ ((r : ℝ) / ((c : ℝ) * (r + s))) *
      Zst W c b B C ^ (((a : ℝ) * r * s) / ((b : ℝ) * c * (r + s)))

open PottsLocalFields.Stability in
/-- Theorem 4.1. The rate is chosen before the temperature and the graph. -/
def Stable : Prop :=
  ∀ {q d : ℕ}, 2 ≤ q → 2 ≤ d → ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ico 0 1 →
  ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree d →
    partFun G (W q x) (symm q x) ≤
      Zst (W q x) d d (fun _ => 1) (fun _ => 1) ^ ((Fintype.card V : ℝ) / (2*d)) *
      Real.exp (-η * bad G d)

open PottsLocalFields.Stability in
def Exact : Prop :=
  ∀ {V : Type*} [Fintype V] {q d : ℕ}, 2 ≤ q → 2 ≤ d →
    ∀ {x : ℝ}, x ∈ Set.Ico (0 : ℝ) 1 → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree d →
      (partFun G (W q x) (symm q x) = boundB G (W q x) (symm q x) (fun _ _ => 1) ↔
        IsDisjointUnionOfKdd G d)

/-- Theorem 5.1 and its eigenvalue consequence. -/
def Three : Prop :=
  ∀ {q : ℕ}, q ≤ 3 → ∀ (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm),
    (∀ i j, 0 ≤ W i j) →
    (PairCondition W ↔ AllFields W hW) ∧ (AllFields W hW ↔ CommonTriangle W hW)

def Spectral : Prop :=
  ∀ {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V), q ≤ 3 →
    ∀ (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm), (∀ i j, 0 ≤ W i j) →
    Fintype.card {i // 0 < (LoopGraph.isHermitian_of_isSymm hW).eigenvalues i} ≤ 1 →
    ∀ L : V → Fin q → ℝ, (∀ v i, 0 ≤ L v i) → partFunLoc G W hW L ≤ boundB G W hW L

/-- Proposition 5.2. The two tolerances are independent. -/
def Four : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), ThreeColourable G → HasTriangle G →
    ∀ {ε τ : ℝ}, 0 < ε → 0 < τ →
    ∃ (W : Matrix (Fin 4) (Fin 4) ℝ) (hW : W.IsSymm) (L : V → Fin 4 → ℝ),
      Admissible W hW L ε τ ∧ boundB G W hW L < partFunLoc G W hW L ∧
      (∀ i j, RationalEntry (W i j)) ∧ (∀ v i, RationalEntry (L v i))

def AllDegrees : Prop :=
  ∀ {d : ℕ}, 2 ≤ d →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree d ∧ ThreeColourable G ∧ HasTriangle G

/-- Theorem 5.3, for each fixed pair of positive tolerances. -/
def Five : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {ε τ : ℝ}, 0 < ε → 0 < τ →
    (¬ HasTriangle G ↔
      ∀ (W : Matrix (Fin 5) (Fin 5) ℝ) (hW : W.IsSymm) (L : V → Fin 5 → ℝ),
        Admissible W hW L ε τ → partFunLoc G W hW L ≤ boundB G W hW L)

/-- Theorem 5.3 with no distance restrictions. -/
def FiveAll : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    (¬ HasTriangle G ↔
    ∀ (W : Matrix (Fin 5) (Fin 5) ℝ) (hW : W.IsSymm) (L : V → Fin 5 → ℝ),
      (∀ i j, 0 < W i j) → (∀ i j, ∑ k, W i k = ∑ k, W j k) → Signature W hW →
      (∀ v i, 0 < L v i) → (∀ v, ∑ i, L v i = 1) →
      partFunLoc G W hW L ≤ boundB G W hW L)

end PottsFields.Claims
