module

public import PottsFields.Statements
public import PottsFields.Consequences
public import PottsFields.Exact
public import PottsFields.StabControl
public import PottsFields.Three
public import PottsFields.ThreeControl
public import PottsFields.ExpansionFour

/-! # A reverse Sidorenko inequality for the antiferromagnetic Potts model with local fields
Each proof is checked against the independent propositions in PottsFields.Statements.
Additional direct versions and boundary checks are listed in Audit.lean.
-/

public section
namespace PottsFields
open PottsLocalFields

theorem theorem_1_1 : Claims.LocalBound := by
  intro V _ G q W hW hoff h0 h1 L hl
  by_cases hq : 1 ≤ q
  · exact potts_local_fields_bound hq W hW hoff h0 h1 _ G rfl L hl
  have hempty : IsEmpty (Fin q) := by rw [show q = 0 by omega]; infer_instance
  exact bound_of_pairCondition G (by omega) W hW
    (fun i => isEmptyElim i) (fun i => isEmptyElim i) L hl

theorem theorem_1_1_equality : Claims.Equality := by
  intro V _ G q W hW hn L hl hg
  exact biclique_fields_equality G W hW hn L hl hg

theorem regular_corollary : Claims.Regular := @potts_regular
theorem lemma_2_1 : Claims.Path := @path_ineq
theorem lemma_3_1 : Claims.Triangle := @triangle_ineq

theorem theorem_4_1 : Claims.Stable := @Stability.stable
theorem theorem_4_1_equality : Claims.Exact := @Stability.equality_iff

theorem theorem_5_1 : Claims.Three := @three_equiv
theorem theorem_5_1_spectral : Claims.Spectral := @bound_of_spectrum

theorem proposition_5_2 : Claims.Four := by
  intro V _ G hc ht ε τ he hs
  obtain ⟨W,hW,L,ha,hv,hr⟩ := Four.counterexample G hc ht he hs
  exact ⟨W,hW,L,ha,hv,hr trivial⟩

theorem proposition_5_2_regular : Claims.AllDegrees := @Four.regular
theorem theorem_5_3 : Claims.Five := @Five.characterization

theorem theorem_5_3_unrestricted : Claims.FiveAll := @five_unrestricted

end PottsFields
