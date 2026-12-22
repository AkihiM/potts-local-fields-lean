module

public import PottsFields.ThreeSigns
public import PottsFields.NoTriangle

@[expose] public noncomputable section
namespace PottsFields.PottsLocalFields
open scoped Matrix BigOperators

/-! The double cover lifted with both copies of every field. -/

open scoped Classical
variable {V : Type*} [Fintype V] {q : ℕ}

private lemma cover_edges (G : SimpleGraph V) (f : Sym2 (V × Bool) → ℝ)
    (g : Sym2 V → ℝ)
    (hg : ∀ u v, g s(u,v) = f s((u,false), (v,true)) * f s((v,false), (u,true))) :
    (by classical exact ∏ e ∈ (doubleCover G).edgeFinset, f e) =
    (by classical exact ∏ e ∈ G.edgeFinset, g e) := by
  classical
  let S := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2
  let F : V × V → Sym2 (V × Bool) := fun p => s((p.1,false), (p.2,true))
  have he : (∏ e ∈ (doubleCover G).edgeFinset, f e) = ∏ p ∈ S, f (F p) := by
    symm
    refine Finset.prod_bij (fun p _ => F p) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨u,v⟩ h
      simp [S] at h
      rw [SimpleGraph.mem_edgeFinset]
      exact ⟨h, Bool.false_ne_true⟩
    · rintro ⟨u,v⟩ _ ⟨x,y⟩ _ he
      simpa [F, Sym2.eq_iff] using he
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with ⟨u,b⟩
        rcases y with ⟨v,c⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        change G.Adj u v ∧ b ≠ c at he
        cases b <;> cases c
        · exact (he.2 rfl).elim
        · exact ⟨(u,v), by simp [S, he.1], rfl⟩
        · exact ⟨(v,u), by simp [S, he.1.symm], Sym2.eq_swap⟩
        · exact (he.2 rfl).elim
  rw [he]
  let T := fun e : Sym2 V => Finset.univ.filter fun p : V × V => s(p.1,p.2) = e
  have hu : S = G.edgeFinset.biUnion T := by
    ext ⟨x,y⟩
    simp [T, S, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rw [hu, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hT : T s(u,v) = {(u,v),(v,u)} := by ext ⟨x,y⟩; simp [T]
      rw [hT, Finset.prod_pair (fun h => he.ne (congrArg Prod.fst h)), hg]
  · intro e _ e' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    exact hne (((Finset.mem_filter.mp hp).2).symm.trans (Finset.mem_filter.mp hp').2)

lemma boundB_double_cover (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (p : V → Fin q → ℝ) :
    boundB (doubleCover G) W hW (fun v => p v.1) = boundB G W hW p ^ 2 := by
  classical
  have hd : ∀ x : V × Bool, (doubleCover G).degree x = G.degree x.1 := by
    rintro ⟨v,b⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun u _ => (u,!b)) ?_ ?_ ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu ⊢
      exact ⟨hu, by cases b <;> simp⟩
    · intro u _ w _ h; exact congrArg Prod.fst h
    · rintro ⟨u,c⟩ hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      change G.Adj v u ∧ b ≠ c at hu
      exact ⟨u, (G.mem_neighborFinset v u).mpr hu.1,
        Prod.ext rfl (by cases b <;> cases c <;> simp_all)⟩
  unfold boundB
  rw [mul_pow]
  congr 1
  · rw [Finset.prod_filter, Finset.prod_filter, Fintype.prod_prod_type]
    simp_rw [hd]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases h : G.degree v = 0 <;> simp [sq, h]
  · rw [← Finset.prod_pow]
    apply cover_edges
    intro u v
    change (Zst W _ _ _ _ ^ (_ : ℝ)) ^ 2 = Zst W _ _ _ _ ^ (_ : ℝ) * Zst W _ _ _ _ ^ (_ : ℝ)
    simp only [hd, sq]
    rw [Zst_symm W hW (G.degree u) (G.degree v), mul_comm (G.degree v : ℝ)]

/-! Nonsymmetric edge orientations are used only to name the two endpoints. -/
private def reps (e : Sym2 V) : V × V :=
  Classical.choose (show ∃ p : V × V, s(p.1, p.2) = e from by
    induction e using Sym2.ind with | _ a b => exact ⟨(a,b), rfl⟩)

omit [Fintype V] in
private lemma reps_spec (e : Sym2 V) : s((reps e).1,(reps e).2) = e :=
  Classical.choose_spec (show ∃ p : V × V, s(p.1, p.2) = e from by
    induction e using Sym2.ind with | _ a b => exact ⟨(a,b), rfl⟩)

def paired (W : Matrix (Fin q) (Fin q) ℝ) (b : Bool) (x y : Bool → Fin q) : ℝ :=
  W (x false) (y b) * W (x true) (y (!b))

private lemma paired_symm (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (b : Bool) (x y : Bool → Fin q) : paired W b x y = paired W b y x := by
  cases b
  · exact congrArg₂ (· * ·) (hW.apply _ _) (hW.apply _ _)
  · exact (mul_comm _ _).trans <| congrArg₂ (· * ·) (hW.apply _ _) (hW.apply _ _)

omit [Fintype V] in
private lemma paired_reps (W : Matrix (Fin q) (Fin q) ℝ) (hW : W.IsSymm)
    (b : Bool) (c : V → Bool → Fin q) (u v : V) :
    paired W b (c (reps s(u,v)).1) (c (reps s(u,v)).2) = paired W b (c u) (c v) := by
  rcases Sym2.eq_iff.mp (reps_spec s(u,v)) with h|h <;> rw [h.1,h.2]
  · exact paired_symm _ hW _ _ _

private def pairedTerm (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ)
    (p : V → Fin q → ℝ) (b : Bool) (c : V → Bool → Fin q) : ℝ := by
  classical
  exact (∏ v : V, p v (c v false) * p v (c v true)) *
    (∏ e ∈ G.edgeFinset, paired W b (c (reps e).1) (c (reps e).2))

private lemma quad_formula (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (p : V → Fin q → ℝ) :
    partFunLoc G W hW p ^ 2 = ∑ c : V → Bool → Fin q, pairedTerm G W p false c := by
  classical
  let equiv : (V → Fin q) × (V → Fin q) ≃ (V → Bool → Fin q) :=
    { toFun := fun x v b => if b then x.2 v else x.1 v
      invFun := fun c => (fun v => c v false, fun v => c v true)
      left_inv := fun _ => rfl
      right_inv := fun _ => by funext v b; cases b <;> rfl }
  rw [← Equiv.sum_comp equiv, Fintype.sum_prod_type]
  unfold partFunLoc
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold pairedTerm
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) rfl ?_
  refine Finset.prod_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v => rw [paired_reps W hW]; rfl

private lemma crossed_formula (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (p : V → Fin q → ℝ) :
    partFunLoc (doubleCover G) W hW (fun x => p x.1) =
      ∑ c : V → Bool → Fin q, pairedTerm G W p true c := by
  classical
  let equiv : (V × Bool → Fin q) ≃ (V → Bool → Fin q) := Equiv.curry _ _ _
  rw [← Equiv.sum_comp equiv]
  unfold partFunLoc pairedTerm
  refine Finset.sum_congr (by ext; simp) fun x _ => congrArg₂ (· * ·) ?_ ?_
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Fintype.prod_bool, mul_comm]
    rfl
  · apply cover_edges
    intro u v
    rw [paired_reps W hW]
    exact congrArg₂ (· * ·) rfl (hW.apply _ _)

/-- The order in which the minors are nonpositive need only be total. -/
def SignedMinors (W : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∃ R : Fin q → Fin q → Prop, (∀ i j, R i j ∨ R j i) ∧
    ∀ i j k l, R i j → R k l → W i k * W j l ≤ W i l * W j k

private def switch (σ : V → Bool) : (V → Bool → Fin q) ≃ (V → Bool → Fin q) where
  toFun c v b := c v (Bool.xor b (σ v))
  invFun c v b := c v (Bool.xor b (σ v))
  left_inv c := by funext v b; simp
  right_inv c := by funext v b; simp

omit [Fintype V] in
private lemma paired_switch (W : Matrix (Fin q) (Fin q) ℝ) (c : V → Bool → Fin q)
    (u v : V) (σ : V → Bool) (b : Bool) :
    paired W b (switch σ c u) (switch σ c v) =
      (if b then (1:ℝ) else -1) * (((paired W true (c u) (c v) - paired W false (c u) (c v)) / 2)
        * (signB (σ u) * signB (σ v))) +
      (paired W false (c u) (c v) + paired W true (c u) (c v)) / 2 := by
  simp only [paired, switch, Equiv.coe_fn_mk]
  cases hu : σ u <;> cases hv : σ v <;> cases b <;> norm_num [signB] <;> ring

private lemma ordered_comparison (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ)
    (p : V → Fin q → ℝ) (hWn : ∀ i j, 0 ≤ W i j) (hp : ∀ v i, 0 ≤ p v i)
    (c : V → Bool → Fin q)
    (hc : ∀ u v, paired W false (c u) (c v) ≤ paired W true (c u) (c v)) :
    (∑ σ : V → Bool, pairedTerm G W p false (switch σ c)) ≤
    (∑ σ : V → Bool, pairedTerm G W p true (switch σ c)) := by
  classical
  have hp' : ∀ (σ : V → Bool) v,
      p v (switch σ c v false) * p v (switch σ c v true) = p v (c v false) * p v (c v true) := by
    intro σ v
    simp only [switch, Equiv.coe_fn_mk]
    cases σ v
    · rfl
    · exact mul_comm _ _
  simp only [pairedTerm, hp', paired_switch, Bool.false_eq_true, ↓reduceIte,
    one_mul, neg_one_mul, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun v _ => mul_nonneg (hp _ _) (hp _ _))
  exact spin_sum_comparison G.edgeFinset (fun e => (reps e).1) (fun e => (reps e).2)
    (fun e => (paired W false (c (reps e).1) (c (reps e).2) +
      paired W true (c (reps e).1) (c (reps e).2)) / 2)
    (fun e => (paired W true (c (reps e).1) (c (reps e).2) -
      paired W false (c (reps e).1) (c (reps e).2)) / 2)
    (fun _ => div_nonneg (add_nonneg (mul_nonneg (hWn _ _) (hWn _ _))
      (mul_nonneg (hWn _ _) (hWn _ _))) (by norm_num))
    (fun _ => div_nonneg (sub_nonneg.mpr (hc _ _)) (by norm_num))

theorem crossed_bound (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j) (hm : SignedMinors W)
    (p : V → Fin q → ℝ) (hp : ∀ v i, 0 ≤ p v i) :
    partFunLoc G W hW p ^ 2 ≤ partFunLoc (doubleCover G) W hW (fun x => p x.1) := by
  classical
  rw [quad_formula, crossed_formula]
  obtain ⟨R,ht,h⟩ := hm
  have hav : ∀ b, (Fintype.card (V → Bool) : ℝ) * ∑ c, pairedTerm G W p b c =
      ∑ c, ∑ σ : V → Bool, pairedTerm G W p b (switch σ c) := by
    intro b
    rw [Finset.sum_comm]
    simp_rw [Equiv.sum_comp (switch _) (pairedTerm G W p b), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (V → Bool) : ℝ) by positivity)
  rw [hav, hav]
  refine Finset.sum_le_sum fun c _ => ?_
  let τ : V → Bool := fun v => if R (c v false) (c v true) then false else true
  have ho : ∀ v, R (switch τ c v false) (switch τ c v true) := by
    intro v
    by_cases hh : R (c v false) (c v true)
    · simp [switch, τ, hh]
    · simpa [switch, τ, hh] using (ht _ _).resolve_left hh
  have he : ∀ σ, switch σ (switch τ c) = switch (flipEquiv τ σ) c := by
    intro σ
    funext v b
    simp only [switch, flipEquiv, Equiv.coe_fn_mk, Bool.xor_assoc]
  have hcomp := ordered_comparison G W p hWn hp (switch τ c)
    (fun u v => h _ _ _ _ (ho u) (ho v))
  simp_rw [he] at hcomp
  rw [Equiv.sum_comp (flipEquiv τ) (fun σ => pairedTerm G W p false (switch σ c)),
      Equiv.sum_comp (flipEquiv τ) (fun σ => pairedTerm G W p true (switch σ c))] at hcomp
  exact hcomp

theorem bound_of_signedMinors (G : SimpleGraph V) (W : Matrix (Fin q) (Fin q) ℝ)
    (hW : W.IsSymm) (hWn : ∀ i j, 0 ≤ W i j) (hm : SignedMinors W)
    (p : V → Fin q → ℝ) (hp : ∀ v i, 0 ≤ p v i) :
    partFunLoc G W hW p ≤ boundB G W hW p := by
  classical
  have ht : ∀ u v w, (doubleCover G).Adj u v → (doubleCover G).Adj v w →
      (doubleCover G).Adj w u → False := by
    rintro ⟨u,b⟩ ⟨v,c⟩ ⟨w,d⟩ h1 h2 h3
    exact (show b ≠ c → c ≠ d → d ≠ b → False by
      cases b <;> cases c <;> cases d <;> simp) h1.2 h2.2 h3.2
  have h := (crossed_bound G W hW hWn hm p hp).trans
    (triangle_free_bound _ ht W hW hWn _ (fun v => hp v.1))
  rw [boundB_double_cover] at h
  apply le_of_sq_le_sq h
  unfold boundB
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hp _ _)
    (Finset.prod_nonneg fun e _ => by
      induction e using Sym2.ind with
      | _ u v => exact Real.rpow_nonneg (Zst_nonneg W _ _ _ _ hWn (hp _) (hp _)) _)

end PottsFields.PottsLocalFields
