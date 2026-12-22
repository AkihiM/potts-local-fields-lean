module
public import PottsFields.PottsLocalFields
@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields

/-- The edge product collapses by the degree sum identity. Adapted from P2, K321_GT. -/
lemma boundB_regular {V : Type*} [Fintype V] {q d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j)
    (p : Fin q → ℝ) (hp : ∀ i, 0 ≤ p i) :
    boundB G W hW (fun _ => p) = (Zst W d d p p) ^ ((Fintype.card V : ℝ)/(2*d)) := by
    classical
    have hbound_rw : boundB G W hW (fun _ => p) =
        ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v =>
          Zst W (G.degree v) (G.degree u) p p ^ (((G.degree u : ℝ) * (G.degree v : ℝ))⁻¹),
          fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ e := by
      unfold boundB
      refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun v hv => by
        exfalso; have h0 := (Finset.mem_filter.mp hv).2
        have hd0 : d = 0 := by rw [← h0]; convert (hreg v).symm
        omega) ?_).trans (one_mul _)
      have hdeg_ind : ∀ (x : V) (f1 f2 : Fintype (G.neighborSet x)),
          @SimpleGraph.degree V G x f1 = @SimpleGraph.degree V G x f2 :=
        fun x f1 f2 => congrArg (fun f => @SimpleGraph.degree V G x f) (Subsingleton.elim f1 f2)
      refine Finset.prod_congr (Finset.ext fun e => by simp only [SimpleGraph.mem_edgeFinset]) fun e _ => ?_
      induction e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk]
      exact congrArg₂ (fun d1 d2 => Zst W d2 d1 p p ^ (((d1 : ℝ) * (d2 : ℝ))⁻¹))
        (hdeg_ind u _ _) (hdeg_ind v _ _)
    rw [hbound_rw]
    have hconst : ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => Zst W (G.degree v) (G.degree u) p p ^ (((G.degree u : ℝ) * (G.degree v : ℝ))⁻¹),
          fun u v => by dsimp; rw [Zst_symm W hW, mul_comm]⟩ e =
        Zst W d d p p ^ (((d : ℝ) * (d : ℝ))⁻¹) := fun e _ => by
      induction e using Sym2.ind with | _ u v => simp [hreg u, hreg v]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        ← Real.rpow_natCast _ G.edgeFinset.card,
        ← Real.rpow_mul (Zst_nonneg W d d p p hWn hp hp)]
    congr 1
    have hhs := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, G.degree v = d * Fintype.card V := by
      have hreg' : ∀ v : V, G.degree v = d := hreg
      calc ∑ v : V, G.degree v = ∑ _v : V, d := Finset.sum_congr rfl fun v _ => hreg' v
        _ = d * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [hsum] at hhs
    have hcard_e : (G.edgeFinset.card : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) / 2 := by
      have : (2 : ℝ) * (G.edgeFinset.card : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hhs.symm
      linarith
    rw [hcard_e]
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    field_simp [hd_ne]

theorem potts_regular {V : Type*} [Fintype V] [Nonempty V] {q d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (hq : 1 ≤ q) (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (hoff : ∀ i j, i ≠ j → W i j = 1)
    (hdiag0 : ∀ i, 0 ≤ W i i) (hdiag1 : ∀ i, W i i ≤ 1)
    (p : Fin q → ℝ) (hp : ∀ i, 0 ≤ p i) :
    partFunP G W hW p ^ ((Fintype.card V : ℝ)⁻¹) ≤
    partFunP (completeBipartite d) W hW p ^ (((2 * d : ℕ) : ℝ)⁻¹) := by
  have hWn : ∀ i j, 0 ≤ W i j := fun i j =>
    if h : i = j then h ▸ hdiag0 i else by rw [hoff i j h]; norm_num
  have hbound := potts_local_fields_bound hq W hW hoff hdiag0 hdiag1 _ G rfl (fun _ => p) (fun _ => hp)
  have hL : partFunLoc G W hW (fun _ => p) = partFunP G W hW p := rfl
  have hR := boundB_regular G hd hreg W hW hWn p hp
  rw [hL, hR, Zst_eq_partFunP_Kdd W hW d p] at hbound
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hrpow := Real.rpow_le_rpow
    (partFunP_nonneg G W hW p hWn hp)
    hbound (inv_nonneg.mpr hV_pos.le)
  rw [← Real.rpow_mul (partFunP_nonneg (completeBipartite d) W hW p
        hWn hp)] at hrpow
  refine hrpow.trans_eq ?_
  congr 1; push_cast; field_simp [hV_pos.ne']

end PottsFields.PottsLocalFields
