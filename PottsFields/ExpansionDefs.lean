module

public import PottsFields.PottsLocalFields

@[expose] public noncomputable section

open scoped Matrix BigOperators Topology
open Filter

namespace PottsFields.PottsLocalFields.Expansion

/-- The third joint moment of a triangle. -/
def tri {q : ℕ} (R : Matrix (Fin q) (Fin q) ℝ) (A B C : Fin q → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, A i * B j * C k * R i j * R j k * R k i

/-- Ordered triples, so every unoriented triangle occurs six times. -/
def triangleSum {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V)
    (R : Matrix (Fin q) (Fin q) ℝ) (L : V → Fin q → ℝ) : ℝ := by
  classical
  exact ∑ u, ∑ v, ∑ w,
    if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then tri R (L u) (L v) (L w) else 0

/-- Positivity of the sum of triangle moments suffices at the centred perturbation. -/
def Violations.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {q : ℕ} (G : SimpleGraph V) (L : V → Fin q → ℝ)
    (W : ℝ → Matrix (Fin q) (Fin q) ℝ) (hW : ∀ t, (W t).IsSymm)
    (R : Matrix (Fin q) (Fin q) ℝ) (_hR : R.IsSymm)
    (S : ℝ → Matrix (Fin q) (Fin q) ℝ) (_hS : ∀ i j, ContinuousAt (fun t => S t i j) 0)
    (_heq : ∀ᶠ t in 𝓝 0, ∀ i j, W t i j = 1 + t * (R i j + t * S t i j))
    (_hL : ∀ u, ∑ i, L u i = 1)
    (_hc : ∀ u v, G.Adj u v → ∀ j, L v j ≠ 0 → ∑ i, L u i * R i j = 0)
    (_ht : 0 < triangleSum G R L),
    ∀ᶠ t in 𝓝[>] (0 : ℝ), boundB G (W t) (hW t) L < partFunLoc G (W t) (hW t) L

end PottsFields.PottsLocalFields.Expansion
