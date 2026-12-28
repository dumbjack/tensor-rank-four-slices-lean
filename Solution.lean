module

public import Mathlib

@[expose] public section

namespace Arxiv.Arxiv0805_3777

/-- The space of complex tensors of a fixed format, topologised as the finite-dimensional complex
vector space that it is. -/
noncomputable scoped instance instTopologicalSpaceHolor {ds : List ℕ} :
    TopologicalSpace (Holor ℂ ds) :=
  inferInstanceAs <| TopologicalSpace (HolorIndex ds → ℂ)

/--
`IsGenericRank ds r` says that `r` is the generic rank of complex tensors of format `ds`: the
tensors of rank `r` contain a dense open set.

This is the form the sources establish: the tensors of rank other than the generic rank lie in a
proper algebraic subset [Fri12, Theorem 3.4]. It determines `r` uniquely, by
`IsGenericRank.unique`.
-/
def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r

section Helpers

/-! ## Part 1: 3-Tensor Indexing & Polynomial Non-Dominance (Dimension-Count Lower Bound) -/

private def mkIdx3 {m₁ m₂ m₃ : ℕ} (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    HolorIndex [m₁, m₂, m₃] :=
  ⟨[i.val, j.val, k.val], by simp [i.isLt, j.isLt, k.isLt]⟩

private def idx3Equiv (m₁ m₂ m₃ : ℕ) :
    (Fin m₁ × Fin m₂ × Fin m₃) ≃ HolorIndex [m₁, m₂, m₃] where
  toFun p := mkIdx3 p.1 p.2.1 p.2.2
  invFun idx :=
    match idx with
    | ⟨[i, j, k], hlt⟩ =>
      have h1 : i < m₁ := (List.forall₂_cons.mp hlt).1
      have h2 : j < m₂ := (List.forall₂_cons.mp (List.forall₂_cons.mp hlt).2).1
      have h3 : k < m₃ :=
        (List.forall₂_cons.mp (List.forall₂_cons.mp (List.forall₂_cons.mp hlt).2).2).1
      (⟨i, h1⟩, ⟨j, h2⟩, ⟨k, h3⟩)
  left_inv := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
    rfl
  right_inv := by
    rintro ⟨l, hl⟩
    rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | _⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · rfl
    · simp at hl

private def holor3Homeomorph (m₁ m₂ m₃ : ℕ) :
    (Fin m₁ × Fin m₂ × Fin m₃ → ℂ) ≃ₜ Holor ℂ [m₁, m₂, m₃] where
  toFun y idx := y ((idx3Equiv m₁ m₂ m₃).symm idx)
  invFun T p := T (idx3Equiv m₁ m₂ m₃ p)
  left_inv y := funext fun p => by simp
  right_inv T := funext fun idx => by simp
  continuous_toFun := continuous_pi fun idx => continuous_apply ((idx3Equiv m₁ m₂ m₃).symm idx)
  continuous_invFun := continuous_pi fun p => continuous_apply (idx3Equiv m₁ m₂ m₃ p)

private abbrev TensorIdx (m₁ m₂ m₃ : ℕ) : Type :=
  Fin m₁ × Fin m₂ × Fin m₃

private lemma eval₂_optionEquivLeft {σ : Type*}
    (z : ℂ) (w : σ → ℂ) (q : MvPolynomial (Option σ) ℂ) :
    Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom z (MvPolynomial.optionEquivLeft ℂ σ q) =
      MvPolynomial.aeval (Option.elim' z w) q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.optionEquivLeft_C]
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, Polynomial.eval₂_add, map_add, h₁, h₂]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, map_mul, hp, MvPolynomial.aeval_X]
    cases o with
    | none => simp [MvPolynomial.optionEquivLeft_X_none]
    | some s => simp [MvPolynomial.optionEquivLeft_X_some]

/-- A multivariate polynomial over `ℂ` vanishing on a nonempty open set is identically zero. -/
private lemma mvPolynomial_eq_zero_of_eq_zero_on_open
    {τ : Type} [Fintype τ] [DecidableEq τ]
    (q : MvPolynomial τ ℂ) {V : Set (τ → ℂ)} (hVopen : IsOpen V) (hVne : V.Nonempty)
    (hq : ∀ y ∈ V, MvPolynomial.aeval y q = 0) : q = 0 := by
  induction hn : Fintype.card τ generalizing τ with
  | zero =>
    have : IsEmpty τ := Fintype.card_eq_zero_iff.mp hn
    obtain ⟨y, hyV⟩ := hVne
    have h0 := hq y hyV
    rw [MvPolynomial.eq_C_of_isEmpty q] at h0 ⊢
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
    rw [h0, map_zero]
  | succ n ih =>
    obtain ⟨y₀, hy₀⟩ := hVne
    have hnonempty : Nonempty τ := Fintype.card_pos_iff.mp (by omega)
    let t₀ : τ := Classical.arbitrary τ
    let e : Option {t : τ // t ≠ t₀} ≃ τ := Equiv.optionSubtypeNe t₀
    let q' : MvPolynomial (Option {t : τ // t ≠ t₀}) ℂ := MvPolynomial.rename e.symm q
    suffices hq' : q' = 0 by
      have h1 : MvPolynomial.rename e q' = 0 := by rw [hq', map_zero]
      have h2 : MvPolynomial.rename e q' = q := by
        have hcomp : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
        simp only [q', MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id]
        rfl
      exact h2 ▸ h1
    let p : Polynomial (MvPolynomial {t : τ // t ≠ t₀} ℂ) :=
      MvPolynomial.optionEquivLeft ℂ {t : τ // t ≠ t₀} q'
    suffices hp : p = 0 by
      exact (MvPolynomial.optionEquivLeft ℂ {t : τ // t ≠ t₀}).injective (by simpa [p] using hp)
    let φ : ℂ × ({t : τ // t ≠ t₀} → ℂ) → (τ → ℂ) :=
      fun ⟨z, w⟩ t => if h : t = t₀ then z else w ⟨t, h⟩
    have hφ_cont : Continuous φ := by
      apply continuous_pi
      intro t
      by_cases h : t = t₀
      · simp [φ, h]; exact continuous_fst
      · simp [φ, h]; exact (continuous_apply (⟨t, h⟩ : {t : τ // t ≠ t₀})).comp continuous_snd
    have hφ_y₀ : φ (y₀ t₀, fun t => y₀ t.1) = y₀ := by
      ext t; by_cases h : t = t₀ <;> simp [φ, h]
    have hmem : (y₀ t₀, fun t : {t : τ // t ≠ t₀} => y₀ t.1) ∈ φ ⁻¹' V := by
      simpa [hφ_y₀] using hy₀
    have hopen' : IsOpen (φ ⁻¹' V) := hVopen.preimage hφ_cont
    rw [isOpen_prod_iff] at hopen'
    obtain ⟨U₁, U₂, hU₁, hU₂, hz₀, hw₀, hprod⟩ := hopen' _ _ hmem
    have hcard : Fintype.card {t : τ // t ≠ t₀} = n := by
      have h := Fintype.card_congr e
      rw [Fintype.card_option, hn] at h
      omega
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    simp only [Polynomial.coeff_zero]
    refine ih (p.coeff k) hU₂ ⟨fun t => y₀ t.1, hw₀⟩ (fun w hw => ?_) hcard
    let r : Polynomial ℂ := p.map (MvPolynomial.aeval w).toRingHom
    have hr_zero_on_U₁ : ∀ z ∈ U₁, r.eval z = 0 := by
      intro z hz
      have hmemV : φ (z, w) ∈ V := hprod (Set.mk_mem_prod hz hw)
      have hqv : MvPolynomial.aeval (φ (z, w)) q = 0 := hq _ hmemV
      have hev : r.eval z = MvPolynomial.aeval (φ (z, w)) q := by
        simp only [r, p, Polynomial.eval_map]
        rw [eval₂_optionEquivLeft z w q', MvPolynomial.aeval_rename]
        congr 1
        ext t
        rcases eq_or_ne t t₀ with rfl | hne
        · have hnone : e.symm t₀ = none := e.symm_apply_eq.mpr rfl
          simp [φ, hnone]
        · have hsome : e.symm t = some ⟨t, hne⟩ := e.symm_apply_eq.mpr rfl
          simp [φ, hne, hsome]
      rw [hev, hqv]
    have hU₁_inf : U₁.Infinite := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU₁ (y₀ t₀) hz₀
      have hinf : (Metric.ball (y₀ t₀) ε).Infinite := by
        have hsub : (fun m : ℕ => y₀ t₀ + ((ε / (m + 2 : ℝ)) : ℂ)) '' Set.univ ⊆
            Metric.ball (y₀ t₀) ε := by
          rintro _ ⟨m, -, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          have hcast : ((ε / (m + 2 : ℝ)) : ℂ) = Complex.ofReal (ε / ((m : ℝ) + 2)) := by
            push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact div_lt_self hε (by linarith)
        refine Set.Infinite.mono hsub (Set.infinite_univ.image ?_)
        intro a _ b _ hab
        have h1 : ((ε / (a + 2 : ℝ)) : ℂ) = ((ε / (b + 2 : ℝ)) : ℂ) := add_left_cancel hab
        have h2 : ε / ((a : ℝ) + 2) = ε / ((b : ℝ) + 2) :=
          Complex.ofReal_injective (by simpa using h1)
        have h3 : (a : ℝ) + 2 = (b : ℝ) + 2 := by
          have := (div_eq_div_iff (by positivity) (by positivity)).mp h2
          nlinarith
        exact_mod_cast (by linarith : (a : ℝ) = b)
      exact hinf.mono hball
    have hr0 : r = 0 := by
      by_contra hne
      have hsub : U₁ ⊆ (r.roots.toFinset : Set ℂ) := fun z hz => by
        simp [Polynomial.mem_roots hne, Polynomial.IsRoot, hr_zero_on_U₁ z hz]
      exact hU₁_inf ((r.roots.toFinset.finite_toSet).subset hsub)
    have hcoeff : r.coeff k = 0 := by rw [hr0, Polynomial.coeff_zero]
    simpa [r, Polynomial.coeff_map] using hcoeff

private lemma continuous_mvPolynomial_aeval {τ : Type} [Fintype τ] (g : MvPolynomial τ ℂ) :
    Continuous (fun y : τ → ℂ => MvPolynomial.aeval y g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p t hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (continuous_apply t)

/-- The nonvanishing locus of a nonzero multivariate polynomial over `ℂ` is open and dense. -/
private lemma dense_open_nonvanishing_mvPolynomial
    {τ : Type} [Fintype τ] [DecidableEq τ]
    {g : MvPolynomial τ ℂ} (hg : g ≠ 0) :
    IsOpen {y : τ → ℂ | MvPolynomial.aeval y g ≠ 0} ∧
    Dense {y : τ → ℂ | MvPolynomial.aeval y g ≠ 0} := by
  refine ⟨isOpen_ne.preimage (continuous_mvPolynomial_aeval g), ?_⟩
  rw [dense_iff_inter_open]
  intro V hVopen hVne
  by_contra hdisj
  have hzero : ∀ y ∈ V, MvPolynomial.aeval y g = 0 := by
    intro y hy
    by_contra hne
    exact hdisj ⟨y, hy, hne⟩
  exact hg (mvPolynomial_eq_zero_of_eq_zero_on_open g hVopen hVne hzero)

/-- Algebraic dimension-count non-dominance: for any polynomial map `P : τ → MvPolynomial σ ℂ`
with `Fintype.card σ < Fintype.card τ`, there exists a nonzero polynomial `g : MvPolynomial τ ℂ`
vanishing identically on the image of `P`. -/
private lemma exists_nonzero_poly_vanishing_on_range_of_card_lt
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (hcard : Fintype.card σ < Fintype.card τ)
    (P : τ → MvPolynomial σ ℂ) :
    ∃ g : MvPolynomial τ ℂ, g ≠ 0 ∧
      ∀ x : σ → ℂ, MvPolynomial.aeval (fun j => MvPolynomial.aeval x (P j)) g = 0 := by
  set N := Fintype.card σ
  set M := Fintype.card τ
  set d := (Finset.univ.sup fun j : τ => (P j).totalDegree) + 1
  have hd_pos : 1 ≤ d := by omega
  have hP_deg : ∀ j : τ, (P j).totalDegree ≤ d := fun j =>
    le_trans (Finset.le_sup (f := fun j : τ => (P j).totalDegree) (Finset.mem_univ j)) (by omega)
  set D := (M * d + 1) ^ N + 1
  have hD_pos : 1 ≤ D := by omega
  set B := M * D * d + 1
  have hdim_lt : B ^ N < D ^ M := by
    have hB_le : B ≤ (M * d + 1) * D := by
      dsimp only [B]
      nlinarith
    have hstep1 : B ^ N ≤ ((M * d + 1) * D) ^ N := Nat.pow_le_pow_left hB_le N
    have hstep2 : ((M * d + 1) * D) ^ N = (M * d + 1) ^ N * D ^ N := mul_pow _ _ _
    have hstep3 : (M * d + 1) ^ N * D ^ N < D * D ^ N := by
      have hDN_pos : 0 < D ^ N := Nat.pow_pos (by omega)
      exact Nat.mul_lt_mul_of_pos_right (by omega) hDN_pos
    have hstep4 : D * D ^ N = D ^ (N + 1) := by rw [pow_succ']
    have hstep5 : D ^ (N + 1) ≤ D ^ M := Nat.pow_le_pow_right (by omega) hcard
    omega
  -- Construct the linear map from box-degree `< D` polynomials in `τ` to box-degree `< B`
  -- coefficients in `σ`
  let mon : (τ → Fin D) → MvPolynomial τ ℂ := fun e =>
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (e j).val) 1
  let L : ((τ → Fin D) → ℂ) →ₗ[ℂ] ((σ → Fin B) → ℂ) :=
    { toFun := fun c k =>
        (MvPolynomial.aeval P (∑ e : τ → Fin D, MvPolynomial.C (c e) * mon e)).coeff
          (Finsupp.equivFunOnFinite.symm fun i => (k i).val)
      map_add' := fun c₁ c₂ => by
        ext k
        have hsum : ∑ e : τ → Fin D, MvPolynomial.C (c₁ e + c₂ e) * mon e =
            (∑ e : τ → Fin D, MvPolynomial.C (c₁ e) * mon e) +
            (∑ e : τ → Fin D, MvPolynomial.C (c₂ e) * mon e) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => by rw [map_add, add_mul]
        simp only [Pi.add_apply]
        rw [hsum, map_add]
        rfl
      map_smul' := fun a c => by
        ext k
        have hsum : ∑ e : τ → Fin D, MvPolynomial.C (a * c e) * mon e =
            MvPolynomial.C a * ∑ e : τ → Fin D, MvPolynomial.C (c e) * mon e := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by rw [map_mul, mul_assoc]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [hsum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C_mul] }
  have hfinrank : Module.finrank ℂ ((σ → Fin B) → ℂ) < Module.finrank ℂ ((τ → Fin D) → ℂ) := by
    simp only [Module.finrank_pi, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    exact hdim_lt
  have hnot_inj : ¬ Function.Injective L := fun hinj =>
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hfinrank
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨c, hcL, hcne⟩ := hnot_inj
  let g : MvPolynomial τ ℂ := ∑ e : τ → Fin D, MvPolynomial.C (c e) * mon e
  refine ⟨g, ?_, ?_⟩
  · -- Show `g ≠ 0`
    intro hg0
    apply hcne
    ext e₀
    have hcoeff : g.coeff (Finsupp.equivFunOnFinite.symm fun j => (e₀ j).val) = c e₀ := by
      simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, mon,
        MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e _ he
        have hne_fs : (Finsupp.equivFunOnFinite.symm fun j => (e j).val) ≠
            (Finsupp.equivFunOnFinite.symm fun j => (e₀ j).val) := by
          intro heq
          apply he
          ext j
          exact congrFun (Finsupp.equivFunOnFinite.symm.injective heq) j
        simp [hne_fs]
      · intro h; exact absurd (Finset.mem_univ e₀) h
    rw [← hcoeff, hg0]
    rfl
  · -- Show `MvPolynomial.aeval P g = 0`, hence `g` vanishes on `range P`
    have hfg : MvPolynomial.aeval P g = 0 := by
      have hdeg_g : (MvPolynomial.aeval P g).totalDegree ≤ M * D * d := by
        have hmon_deg : ∀ e : τ → Fin D,
            (MvPolynomial.aeval P (MvPolynomial.C (c e) * mon e)).totalDegree ≤ M * D * d := by
          intro e
          have heval : MvPolynomial.aeval P (mon e) = ∏ j : τ, P j ^ (e j).val := by
            simp only [mon, MvPolynomial.aeval_monomial, map_one, one_mul]
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            refine Finset.prod_congr rfl fun j _ => rfl
          rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, heval]
          calc (MvPolynomial.C (c e) * ∏ j : τ, P j ^ (e j).val).totalDegree
              ≤ (MvPolynomial.C (c e)).totalDegree + (∏ j : τ, P j ^ (e j).val).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ = (∏ j : τ, P j ^ (e j).val).totalDegree := by simp
            _ ≤ ∑ j : τ, (P j ^ (e j).val).totalDegree := by
                have hprod_deg : ∀ (S : Finset τ),
                    (∏ j ∈ S, P j ^ (e j).val).totalDegree ≤
                      ∑ j ∈ S, (P j ^ (e j).val).totalDegree := by
                  intro S
                  induction S using Finset.induction_on with
                  | empty => simp
                  | insert j S hj ih =>
                    rw [Finset.prod_insert hj, Finset.sum_insert hj]
                    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)
                exact hprod_deg Finset.univ
            _ ≤ ∑ j : τ, (e j).val * (P j).totalDegree :=
                Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow _ _
            _ ≤ ∑ _j : τ, D * d :=
                Finset.sum_le_sum fun j _ =>
                  Nat.mul_le_mul (le_of_lt (e j).isLt) (hP_deg j)
            _ = M * (D * d) := by
                simp [M]
            _ = M * D * d := by ring
        have hsum_deg : ∀ (S : Finset (τ → Fin D)),
            (∑ e ∈ S, MvPolynomial.aeval P (MvPolynomial.C (c e) * mon e)).totalDegree ≤ M * D * d := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert e S he ih =>
            rw [Finset.sum_insert he]
            exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hmon_deg e) ih)
        rw [map_sum]
        exact hsum_deg Finset.univ
      apply MvPolynomial.ext
      intro s
      change (MvPolynomial.aeval P g).coeff s = 0
      by_cases hs : ∀ i : σ, s i < B
      · let k : σ → Fin B := fun i => ⟨s i, hs i⟩
        have hks : (Finsupp.equivFunOnFinite.symm fun i => (k i).val) = s := by
          ext i; rfl
        have hLk : L c k = 0 := congrFun hcL k
        simpa [L, g, hks] using hLk
      · push Not at hs
        obtain ⟨i₀, hi₀⟩ := hs
        by_contra hne0
        have hmem : s ∈ (MvPolynomial.aeval P g).support :=
          MvPolynomial.mem_support_iff.mpr hne0
        have hle_deg : s.sum (fun _ n => n) ≤ (MvPolynomial.aeval P g).totalDegree :=
          MvPolynomial.le_totalDegree hmem
        have hi₀_le : s i₀ ≤ s.sum (fun _ n => n) :=
          Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by omega))
        omega
    intro x
    have hcomp : MvPolynomial.aeval (fun j => MvPolynomial.aeval x (P j)) g =
        MvPolynomial.aeval x (MvPolynomial.aeval P g) := by
      rw [← AlgHom.comp_apply]
      congr 1
      ext j
      simp
    rw [hcomp, hfg, map_zero]

/-! ## Part 2: Chart Covering of Rank-`≤ r` Tensors & Dense Open Lower Bound -/

private lemma cprankMax1_eq_outer {m₁ m₂ m₃ : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (h : Holor.CPRankMax1 T) :
    ∃ (a : Fin m₁ → ℂ) (b : Fin m₂ → ℂ) (c : Fin m₃ → ℂ),
      ∀ i j k, T (mkIdx3 i j k) = a i * b j * c k := by
  cases h with
  | cons a₁ b₁ hb₁ =>
    cases hb₁ with
    | cons a₂ b₂ hb₂ =>
      cases hb₂ with
      | cons a₃ b₃ hb₃ =>
        cases hb₃ with
        | nil =>
          refine ⟨fun i => a₁ ⟨[i.val], by simp [i.isLt]⟩,
            fun j => a₂ ⟨[j.val], by simp [j.isLt]⟩,
            fun k => a₃ ⟨[k.val], by simp [k.isLt]⟩ * b₃ ⟨[], by simp⟩,
            fun i j k => ?_⟩
          simp [mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop]
          ring

private lemma cprankMax_mono {m₁ m₂ m₃ n m : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (hnm : n ≤ m) (h : Holor.CPRankMax n T) : Holor.CPRankMax m T := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    rwa [hn] at h
  | succ m ih =>
    by_cases hle : n ≤ m
    · have h0 : Holor.CPRankMax1 (0 : Holor ℂ [m₁, m₂, m₃]) := by
        have hz : (0 : Holor ℂ [m₁, m₂, m₃]) =
            Holor.mul (fun _ : HolorIndex [m₁] => (0 : ℂ))
              (Holor.mul (fun _ : HolorIndex [m₂] => (0 : ℂ))
                (Holor.mul (fun _ : HolorIndex [m₃] => (0 : ℂ))
                  (fun _ : HolorIndex [] => (0 : ℂ)))) := by
          funext idx; simp [Holor.mul]; rfl
        rw [hz]
        exact Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
          (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))
      have hadd : (0 : Holor ℂ [m₁, m₂, m₃]) + T = T := zero_add T
      rw [← hadd]
      exact Holor.CPRankMax.succ m 0 T h0 (ih hle)
    · have heq : n = m + 1 := by omega
      rwa [heq] at h

private lemma cprankMax_eq_sum_outer {m₁ m₂ m₃ r : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (h : Holor.CPRankMax r T) :
    ∃ (a : Fin r → Fin m₁ → ℂ) (b : Fin r → Fin m₂ → ℂ) (c : Fin r → Fin m₃ → ℂ),
      ∀ i j k, T (mkIdx3 i j k) = ∑ t : Fin r, a t i * b t j * c t k := by
  induction r generalizing T with
  | zero =>
    cases h with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i j k => by rfl⟩
  | succ r ih =>
    cases h with
    | succ =>
      rename_i x y hx hy
      obtain ⟨ax, bx, cx, hxe⟩ := cprankMax1_eq_outer hx
      obtain ⟨ay, by_, cy, hye⟩ := ih hy
      refine ⟨Fin.cons ax ay, Fin.cons bx by_, Fin.cons cx cy, fun i j k => ?_⟩
      change x (mkIdx3 i j k) + y (mkIdx3 i j k) = _
      rw [hxe, hye, Fin.sum_univ_succ]
      rfl

private abbrev ChartParam (m₁ m₂ m₃ r : ℕ) (ch : Fin r → Fin m₁ × Fin m₂) : Type :=
  (Σ t : Fin r, {i : Fin m₁ // i ≠ (ch t).1}) ⊕
  (Σ t : Fin r, {j : Fin m₂ // j ≠ (ch t).2}) ⊕
  (Fin r × Fin m₃)

private noncomputable def chartPoly {m₁ m₂ m₃ r : ℕ} (ch : Fin r → Fin m₁ × Fin m₂) :
    TensorIdx m₁ m₂ m₃ → MvPolynomial (ChartParam m₁ m₂ m₃ r ch) ℂ :=
  fun ⟨i, j, k⟩ =>
    ∑ t : Fin r,
      (if hi : i = (ch t).1 then (1 : MvPolynomial _ ℂ)
        else MvPolynomial.X (Sum.inl ⟨t, ⟨i, hi⟩⟩)) *
      (if hj : j = (ch t).2 then (1 : MvPolynomial _ ℂ)
        else MvPolynomial.X (Sum.inr (Sum.inl ⟨t, ⟨j, hj⟩⟩))) *
      MvPolynomial.X (Sum.inr (Sum.inr (t, k)))

private lemma chartParam_card {m₁ m₂ m₃ r : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (ch : Fin r → Fin m₁ × Fin m₂) :
    Fintype.card (ChartParam m₁ m₂ m₃ r ch) = r * (m₁ - 1 + (m₂ - 1) + m₃) := by
  have h1 : ∀ t : Fin r, Fintype.card {i : Fin m₁ // i ≠ (ch t).1} = m₁ - 1 := fun t => by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe (ch t).1)
    rw [Fintype.card_option, Fintype.card_fin] at h
    omega
  have h2 : ∀ t : Fin r, Fintype.card {j : Fin m₂ // j ≠ (ch t).2} = m₂ - 1 := fun t => by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe (ch t).2)
    rw [Fintype.card_option, Fintype.card_fin] at h
    omega
  simp only [ChartParam, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, h1, h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private lemma dense_open_cprank_gt_of_dim_lt {m₁ m₂ m₃ r : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hdim : r * (m₁ - 1 + (m₂ - 1) + m₃) < m₁ * m₂ * m₃) :
    ∃ U : Set (Holor ℂ [m₁, m₂, m₃]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, r + 1 ≤ T.cprank := by
  classical
  have hchart_poly : ∀ ch : Fin r → Fin m₁ × Fin m₂,
      ∃ g : MvPolynomial (TensorIdx m₁ m₂ m₃) ℂ, g ≠ 0 ∧
        ∀ x : ChartParam m₁ m₂ m₃ r ch → ℂ,
          MvPolynomial.aeval (fun idx => MvPolynomial.aeval x (chartPoly ch idx)) g = 0 := by
    intro ch
    apply exists_nonzero_poly_vanishing_on_range_of_card_lt
    rw [chartParam_card hm₁ hm₂ ch]
    simpa [TensorIdx, Fintype.card_prod, Fintype.card_fin, mul_assoc] using hdim
  choose g hg_ne hg_van using hchart_poly
  let g_all : MvPolynomial (TensorIdx m₁ m₂ m₃) ℂ := ∏ ch : Fin r → Fin m₁ × Fin m₂, g ch
  have hg_all_ne : g_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ch _ => hg_ne ch
  obtain ⟨hUvec_open, hUvec_dense⟩ := dense_open_nonvanishing_mvPolynomial hg_all_ne
  let e := holor3Homeomorph m₁ m₂ m₃
  let Uvec : Set (TensorIdx m₁ m₂ m₃ → ℂ) := {y | MvPolynomial.aeval y g_all ≠ 0}
  refine ⟨e '' Uvec, e.isOpenMap _ hUvec_open,
    e.surjective.denseRange.dense_image e.continuous hUvec_dense, ?_⟩
  rintro T ⟨y, hyU, rfl⟩
  by_contra hlt
  push Not at hlt
  have hle : (e y).cprank ≤ r := by omega
  have hspec : Holor.CPRankMax (e y).cprank (e y) :=
    Nat.find_spec (p := fun n => Holor.CPRankMax n (e y))
      ⟨[m₁, m₂, m₃].prod, Holor.cprankMax_upper_bound (e y)⟩
  have hmax : Holor.CPRankMax r (e y) := cprankMax_mono hle hspec
  obtain ⟨a, b, c, habc⟩ := cprankMax_eq_sum_outer hmax
  -- Choose normalized chart `ch` and parameter `x` realizing `y`
  let ch : Fin r → Fin m₁ × Fin m₂ := fun t =>
    if h : (∃ i : Fin m₁, a t i ≠ 0) ∧ (∃ j : Fin m₂, b t j ≠ 0) then
      (Classical.choose h.1, Classical.choose h.2)
    else
      (⟨0, hm₁⟩, ⟨0, hm₂⟩)
  let x : ChartParam m₁ m₂ m₃ r ch → ℂ := fun
    | Sum.inl ⟨t, ⟨i, _⟩⟩ =>
      if h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0) then
        (a t (Classical.choose h.1))⁻¹ * a t i
      else 0
    | Sum.inr (Sum.inl ⟨t, ⟨j, _⟩⟩) =>
      if h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0) then
        (b t (Classical.choose h.2))⁻¹ * b t j
      else 0
    | Sum.inr (Sum.inr (t, k)) =>
      if h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0) then
        a t (Classical.choose h.1) * b t (Classical.choose h.2) * c t k
      else 0
  have hy_eq : y = fun idx => MvPolynomial.aeval x (chartPoly ch idx) := by
    ext ⟨i, j, k⟩
    have h1 : y (i, j, k) = (e y) (mkIdx3 i j k) :=
      (congrArg y ((idx3Equiv m₁ m₂ m₃).left_inv (i, j, k))).symm
    rw [h1, habc i j k]
    simp only [chartPoly, map_sum, map_mul, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0)
    · have ha0 : a t (Classical.choose h.1) ≠ 0 := Classical.choose_spec h.1
      have hb0 : b t (Classical.choose h.2) ≠ 0 := Classical.choose_spec h.2
      have hch1 : (ch t).1 = Classical.choose h.1 := by simp [ch, h]
      have hch2 : (ch t).2 = Classical.choose h.2 := by simp [ch, h]
      have hx_c : x (Sum.inr (Sum.inr (t, k))) =
          a t (Classical.choose h.1) * b t (Classical.choose h.2) * c t k := dite_eq_left h
      by_cases hi : i = (ch t).1 <;> by_cases hj : j = (ch t).2
      · simp only [hi, hj, ↓reduceDIte, map_one, one_mul, hx_c]
        rw [hch1, hch2]
      · have hx_b : x (Sum.inr (Sum.inl ⟨t, ⟨j, hj⟩⟩)) =
            (b t (Classical.choose h.2))⁻¹ * b t j := dite_eq_left h
        simp only [hi, hj, ↓reduceDIte, map_one, one_mul, MvPolynomial.aeval_X, hx_b, hx_c]
        rw [hch1]
        field_simp [hb0]
      · have hx_a : x (Sum.inl ⟨t, ⟨i, hi⟩⟩) =
            (a t (Classical.choose h.1))⁻¹ * a t i := dite_eq_left h
        simp only [hi, hj, ↓reduceDIte, map_one, mul_one, MvPolynomial.aeval_X, hx_a, hx_c]
        rw [hch2]
        field_simp [ha0]
      · have hx_a : x (Sum.inl ⟨t, ⟨i, hi⟩⟩) =
            (a t (Classical.choose h.1))⁻¹ * a t i := dite_eq_left h
        have hx_b : x (Sum.inr (Sum.inl ⟨t, ⟨j, hj⟩⟩)) =
            (b t (Classical.choose h.2))⁻¹ * b t j := dite_eq_left h
        simp only [hi, hj, ↓reduceDIte, MvPolynomial.aeval_X, hx_a, hx_b, hx_c]
        field_simp [ha0, hb0]
    · have hab0 : a t i * b t j * c t k = 0 := by
        by_contra hne
        exact h ⟨⟨i, fun ha => hne (by simp [ha])⟩, ⟨j, fun hb => hne (by simp [hb])⟩⟩
      have hx_c : x (Sum.inr (Sum.inr (t, k))) = 0 := dite_eq_right h
      rw [hab0, hx_c, mul_zero]
  have hvan_all : MvPolynomial.aeval y g_all = 0 := by
    simp only [g_all, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ch) (by rw [hy_eq]; exact hg_van ch x)
  exact hyU hvan_all

/-! ## Part 3: Dominant Polynomial Map Engine (Chevalley + Nullstellensatz + IFT) -/

/-- Submersion lemma: if a `C¹` map `Φ : (σ → ℂ) → (τ → ℂ)` has surjective Fréchet derivative at
some point `x₀`, then `Set.range Φ` contains a nonempty open set. -/
private lemma exists_nonempty_open_subset_range_of_surjective_fderiv
    {σ τ : Type} [Fintype σ] [Fintype τ]
    {Φ : (σ → ℂ) → (τ → ℂ)} (hΦ : ContDiff ℂ 1 Φ) {x₀ : σ → ℂ}
    (hsurj : Function.Surjective (fderiv ℂ Φ x₀)) :
    ∃ V : Set (τ → ℂ), IsOpen V ∧ V.Nonempty ∧ V ⊆ Set.range Φ := by
  obtain ⟨L_lin, hL_lin⟩ :=
    LinearMap.exists_rightInverse_of_surjective (fderiv ℂ Φ x₀).toLinearMap
      (LinearMap.range_eq_top.mpr hsurj)
  let L : (τ → ℂ) →L[ℂ] (σ → ℂ) := L_lin.toContinuousLinearMap
  let Ψ : (τ → ℂ) → (τ → ℂ) := fun y => Φ (x₀ + L y)
  have hΨ_deriv : HasStrictFDerivAt Ψ (ContinuousLinearEquiv.refl ℂ (τ → ℂ) : (τ → ℂ) →L[ℂ] (τ → ℂ)) 0 := by
    have h1 : HasStrictFDerivAt Φ (fderiv ℂ Φ x₀) x₀ :=
      hΦ.hasStrictFDerivAt (by norm_num)
    have h2 : HasStrictFDerivAt (fun y : τ → ℂ => x₀ + L y) L 0 := by
      simpa using (hasStrictFDerivAt_const x₀ (0 : τ → ℂ)).add L.hasStrictFDerivAt
    have h0 : x₀ + L 0 = x₀ := by simp
    have h1' : HasStrictFDerivAt Φ (fderiv ℂ Φ x₀) (x₀ + L 0) := by rwa [h0]
    have h3 : HasStrictFDerivAt Ψ ((fderiv ℂ Φ x₀).comp L) 0 := h1'.comp 0 h2
    have hcomp : (fderiv ℂ Φ x₀).comp L = (ContinuousLinearEquiv.refl ℂ (τ → ℂ) : (τ → ℂ) →L[ℂ] (τ → ℂ)) := by
      ext y j
      have hy := LinearMap.congr_fun hL_lin y
      exact congrFun hy j
    rwa [hcomp] at h3
  let e := hΨ_deriv.toOpenPartialHomeomorph Ψ
  have h0_src : (0 : τ → ℂ) ∈ e.source := hΨ_deriv.mem_toOpenPartialHomeomorph_source
  refine ⟨e.target, e.open_target, ⟨e 0, e.map_source h0_src⟩, ?_⟩
  intro y hy
  exact ⟨x₀ + L (e.symm y), by simpa [Ψ, e] using e.right_inv hy⟩

/-- In the prime spectrum of an integral domain `R`, any constructible set containing the generic
point `⊥` contains a nonempty basic open `D(g)` (`g ≠ 0`). -/
private lemma exists_basicOpen_subset_of_isConstructible_of_bot_mem
    {R : Type*} [CommRing R] [IsDomain R]
    {s : Set (PrimeSpectrum R)} (hs : Topology.IsConstructible s) :
    ((⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ s →
      ∃ g : R, g ≠ 0 ∧ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆ s) ∧
    ((⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∉ s →
      ∃ g : R, g ≠ 0 ∧ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆ sᶜ) := by
  let botR : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  induction hs using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hUopen _ =>
    constructor
    · intro hbot
      obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hgmem, hgsub⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hbot hUopen
      have hg0 : g ≠ 0 := by
        intro h0
        simp [h0] at hgmem
      exact ⟨g, hg0, hgsub⟩
    · intro hnbot
      refine ⟨1, one_ne_zero, fun q _ hqU => ?_⟩
      obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hgmem, hgsub⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hqU hUopen
      have hg0 : g ≠ 0 := by
        intro h0
        simp [h0] at hgmem
      exact hnbot (hgsub (by simpa [botR, PrimeSpectrum.mem_basicOpen] using hg0))
  | union s _ t _ hs ht =>
    constructor
    · rintro (h | h)
      · obtain ⟨g, hg0, hsub⟩ := hs.1 h
        exact ⟨g, hg0, hsub.trans Set.subset_union_left⟩
      · obtain ⟨g, hg0, hsub⟩ := ht.1 h
        exact ⟨g, hg0, hsub.trans Set.subset_union_right⟩
    · intro h
      have h1 : botR ∉ s := fun hs' => h (Or.inl hs')
      have h2 : botR ∉ t := fun ht' => h (Or.inr ht')
      obtain ⟨g₁, hg₁, hsub₁⟩ := hs.2 h1
      obtain ⟨g₂, hg₂, hsub₂⟩ := ht.2 h2
      refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, fun q hq => ?_⟩
      rw [PrimeSpectrum.basicOpen_mul] at hq
      rintro (hqs | hqt)
      · exact hsub₁ hq.1 hqs
      · exact hsub₂ hq.2 hqt
  | compl s _ hs =>
    exact ⟨fun h => hs.2 h, fun h => by rw [compl_compl]; exact hs.1 (not_not.mp h)⟩

/-- Chevalley + Nullstellensatz: if the range of a polynomial map `Φ : (σ → ℂ) → (τ → ℂ)`
contains a nonempty open set, then it contains the nonvanishing locus of a nonzero polynomial. -/
private lemma exists_nonzero_poly_subset_range
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (P : τ → MvPolynomial σ ℂ)
    {V : Set (τ → ℂ)} (hVopen : IsOpen V) (hVne : V.Nonempty)
    (hVsub : V ⊆ Set.range (fun x : σ → ℂ => fun j : τ => MvPolynomial.aeval x (P j))) :
    ∃ g : MvPolynomial τ ℂ, g ≠ 0 ∧
      ∀ y : τ → ℂ, MvPolynomial.aeval y g ≠ 0 →
        y ∈ Set.range (fun x : σ → ℂ => fun j : τ => MvPolynomial.aeval x (P j)) := by
  let Φ : (σ → ℂ) → (τ → ℂ) := fun x j => MvPolynomial.aeval x (P j)
  let f : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ := MvPolynomial.aeval P
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    apply mvPolynomial_eq_zero_of_eq_zero_on_open q hVopen hVne
    intro y hy
    obtain ⟨x, rfl⟩ := hVsub hy
    have hcomp : MvPolynomial.aeval (Φ x) q = MvPolynomial.aeval x (f q) := by
      simp only [f, Φ]
      rw [← AlgHom.comp_apply]
      congr 1
      ext j
      simp
    rw [hcomp, hq, map_zero]
  have hf_fp : f.toRingHom.FinitePresentation := by
    let : Algebra (MvPolynomial τ ℂ) (MvPolynomial σ ℂ) := f.toRingHom.toAlgebra
    change (algebraMap (MvPolynomial τ ℂ) (MvPolynomial σ ℂ)).FinitePresentation
    rw [RingHom.finitePresentation_algebraMap]
    have hft : Algebra.FiniteType (MvPolynomial τ ℂ) (MvPolynomial σ ℂ) :=
      Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial τ ℂ) (MvPolynomial σ ℂ)
    exact Algebra.FinitePresentation.of_finiteType.mp hft
  have hcons : Topology.IsConstructible (Set.range (PrimeSpectrum.comap f.toRingHom)) :=
    PrimeSpectrum.isConstructible_range_comap hf_fp
  let botτ : PrimeSpectrum (MvPolynomial τ ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  let botσ : PrimeSpectrum (MvPolynomial σ ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  have hbot_mem : botτ ∈ Set.range (PrimeSpectrum.comap f.toRingHom) := by
    refine ⟨botσ, ?_⟩
    ext q
    simp only [botτ, botσ, PrimeSpectrum.comap, Ideal.mem_comap, Ideal.mem_bot,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact ⟨fun h => hf_inj (h.trans (map_zero f).symm), fun h => h ▸ map_zero f⟩
  obtain ⟨g, hg0, hg_sub⟩ :=
    (exists_basicOpen_subset_of_isConstructible_of_bot_mem hcons).1 hbot_mem
  refine ⟨g, hg0, fun y hy => ?_⟩
  let ev : MvPolynomial τ ℂ →+* ℂ := (MvPolynomial.aeval y).toRingHom
  have hev_surj : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, by simp [ev]⟩
  have hm_max : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev hev_surj
  let my : PrimeSpectrum (MvPolynomial τ ℂ) := ⟨RingHom.ker ev, hm_max.isPrime⟩
  have hmy_mem : my ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (MvPolynomial τ ℂ))) := by
    simpa [my, ev, PrimeSpectrum.mem_basicOpen, RingHom.mem_ker] using hy
  obtain ⟨q, hq⟩ := hg_sub hmy_mem
  let I : Ideal (MvPolynomial σ ℂ) := Ideal.map f.toRingHom (RingHom.ker ev)
  have hI_le : I ≤ q.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    have : Ideal.comap f.toRingHom q.asIdeal = RingHom.ker ev := congrArg PrimeSpectrum.asIdeal hq
    exact this.ge
  have hI_ne_top : I ≠ ⊤ := fun htop => q.isPrime.ne_top (top_le_iff.mp (htop ▸ hI_le))
  have hzl_ne : (MvPolynomial.zeroLocus ℂ I).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hrad : I.radical = ⊤ := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ) I, hemp,
        MvPolynomial.vanishingIdeal_empty]
    have h1 : (1 : MvPolynomial σ ℂ) ∈ I.radical := hrad ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := h1
    rw [one_pow] at hk
    exact hI_ne_top (Ideal.eq_top_of_isUnit_mem I hk isUnit_one)
  obtain ⟨x, hx⟩ := hzl_ne
  refine ⟨x, funext fun j => ?_⟩
  have hj_ker : MvPolynomial.X j - MvPolynomial.C (y j) ∈ RingHom.ker ev := by
    simp [ev, RingHom.mem_ker]
  have hj_I : P j - MvPolynomial.C (y j) ∈ I := by
    have hmem : f.toRingHom (MvPolynomial.X j - MvPolynomial.C (y j)) ∈ I :=
      Ideal.mem_map_of_mem f.toRingHom hj_ker
    have heq : f.toRingHom (MvPolynomial.X j - MvPolynomial.C (y j)) = P j - MvPolynomial.C (y j) := by
      simp [f]
    rwa [heq] at hmem
  have hj_eval := hx (P j - MvPolynomial.C (y j)) hj_I
  simp only [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hj_eval
  exact hj_eval

/-! ## Part 4: Generic Rank-`r` Parameterization & Surjective-Jacobian Upper Bound -/

private abbrev ParamIdx (m₁ m₂ m₃ r : ℕ) : Type :=
  (Fin r × Fin m₁) ⊕ (Fin r × Fin m₂) ⊕ (Fin r × Fin m₃)

private noncomputable def rankParamPoly (m₁ m₂ m₃ r : ℕ) :
    TensorIdx m₁ m₂ m₃ → MvPolynomial (ParamIdx m₁ m₂ m₃ r) ℂ :=
  fun ⟨i, j, k⟩ =>
    ∑ t : Fin r,
      MvPolynomial.X (Sum.inl (t, i)) *
      MvPolynomial.X (Sum.inr (Sum.inl (t, j))) *
      MvPolynomial.X (Sum.inr (Sum.inr (t, k)))

private noncomputable def rankParamMap (m₁ m₂ m₃ r : ℕ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) → (TensorIdx m₁ m₂ m₃ → ℂ) :=
  fun p idx => MvPolynomial.aeval p (rankParamPoly m₁ m₂ m₃ r idx)

private lemma rankParamMap_eval {m₁ m₂ m₃ r : ℕ} (p : ParamIdx m₁ m₂ m₃ r → ℂ)
    (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    rankParamMap m₁ m₂ m₃ r p (i, j, k) = ∑ t : Fin r,
      p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) := by
  simp [rankParamMap, rankParamPoly]

private lemma rankParamMap_contDiff (m₁ m₂ m₃ r : ℕ) :
    ContDiff ℂ 1 (rankParamMap m₁ m₂ m₃ r) := by
  rw [contDiff_pi]
  rintro ⟨i, j, k⟩
  have hfun : (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => rankParamMap m₁ m₂ m₃ r p (i, j, k)) =
      fun p => ∑ t : Fin r,
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) :=
    funext fun p => rankParamMap_eval p i j k
  rw [hfun]
  refine ContDiff.sum fun t _ => ?_
  exact ((contDiff_apply ℂ (fun _ => ℂ) (Sum.inl (t, i))).mul
    (contDiff_apply ℂ (fun _ => ℂ) (Sum.inr (Sum.inl (t, j))))).mul
    (contDiff_apply ℂ (fun _ => ℂ) (Sum.inr (Sum.inr (t, k))))

private noncomputable def rankParamDerivLin {m₁ m₂ m₃ r : ℕ}
    (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) →ₗ[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) where
  toFun v idx :=
    let ⟨i, j, k⟩ := idx
    ∑ t : Fin r,
      (v (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * v (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * v (Sum.inr (Sum.inr (t, k))))
  map_add' u v := by
    ext ⟨i, j, k⟩
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  map_smul' c v := by
    ext ⟨i, j, k⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring

private noncomputable def rankParamDeriv {m₁ m₂ m₃ r : ℕ}
    (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) →L[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) :=
  (rankParamDerivLin p₀).toContinuousLinearMap

private lemma rankParam_hasFDerivAt {m₁ m₂ m₃ r : ℕ} (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ) :
    HasFDerivAt (rankParamMap m₁ m₂ m₃ r) (rankParamDeriv p₀) p₀ := by
  let D := rankParamDeriv p₀
  have hDeq : D = ContinuousLinearMap.pi
      (fun idx : TensorIdx m₁ m₂ m₃ => (ContinuousLinearMap.proj idx).comp D) := by
    ext v idx; rfl
  rw [show rankParamDeriv p₀ = D from rfl, hDeq, hasFDerivAt_pi]
  rintro ⟨i, j, k⟩
  have hfun : (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => rankParamMap m₁ m₂ m₃ r p (i, j, k)) =
      fun p => ∑ t : Fin r,
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) :=
    funext fun p => rankParamMap_eval p i j k
  rw [hfun]
  let Lterm : Fin r → ((ParamIdx m₁ m₂ m₃ r → ℂ) →L[ℂ] ℂ) := fun t =>
    (p₀ (Sum.inr (Sum.inr (t, k))) •
      (p₀ (Sum.inr (Sum.inl (t, j))) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i)) +
       p₀ (Sum.inl (t, i)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j))))) +
    (p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j)))) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))
  have hterm : ∀ t : Fin r,
      HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ =>
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))))
        (Lterm t) p₀ := by
    intro t
    have ha : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inl (t, i)))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i))).hasFDerivAt
    have hb : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inl (t, j))))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j)))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j)))).hasFDerivAt
    have hc : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inr (t, k))))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))).hasFDerivAt
    have habc := (ha.mul hb).mul hc
    have hL : Lterm t =
        (((fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inl (t, i))) *
          (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inl (t, j))))) p₀ •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k))) +
          p₀ (Sum.inr (Sum.inr (t, k))) •
            (p₀ (Sum.inl (t, i)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j))) +
            p₀ (Sum.inr (Sum.inl (t, j))) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i)))) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [Lterm, add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.mul_apply,
        smul_eq_mul]
      ring
    rw [hL]
    exact habc
  have hsum : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => ∑ t : Fin r,
      p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))))
      (∑ t : Fin r, Lterm t) p₀ :=
    HasFDerivAt.fun_sum fun t _ => hterm t
  have hLsum : (ContinuousLinearMap.proj (i, j, k)).comp D = ∑ t : Fin r, Lterm t := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [D, rankParamDeriv, rankParamDerivLin, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, sum_apply, Lterm, add_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hLsum]
  exact hsum

private lemma dense_open_cprank_le_of_surjective_deriv {m₁ m₂ m₃ r : ℕ}
    (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ)
    (hsurj_D : Function.Surjective (rankParamDeriv p₀)) :
    ∃ U : Set (Holor ℂ [m₁, m₂, m₃]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r := by
  have hsurj : Function.Surjective (fderiv ℂ (rankParamMap m₁ m₂ m₃ r) p₀) := by
    rw [(rankParam_hasFDerivAt p₀).fderiv]
    exact hsurj_D
  obtain ⟨V, hVopen, hVne, hVsub⟩ :=
    exists_nonempty_open_subset_range_of_surjective_fderiv (rankParamMap_contDiff m₁ m₂ m₃ r) hsurj
  obtain ⟨g, hg0, hg_sub⟩ :=
    exists_nonzero_poly_subset_range (rankParamPoly m₁ m₂ m₃ r) hVopen hVne hVsub
  obtain ⟨hUvec_open, hUvec_dense⟩ := dense_open_nonvanishing_mvPolynomial hg0
  let e := holor3Homeomorph m₁ m₂ m₃
  let Uvec : Set (TensorIdx m₁ m₂ m₃ → ℂ) := {y | MvPolynomial.aeval y g ≠ 0}
  refine ⟨e '' Uvec, e.isOpenMap _ hUvec_open,
    e.surjective.denseRange.dense_image e.continuous hUvec_dense, ?_⟩
  rintro T ⟨y, hyU, rfl⟩
  obtain ⟨p, hp⟩ := hg_sub y hyU
  let term : Fin r → Holor ℂ [m₁, m₂, m₃] := fun t =>
    let a : Holor ℂ [m₁] := fun idx =>
      match idx with
      | ⟨[i], hi⟩ => p (Sum.inl (t, ⟨i, (List.forall₂_cons.mp hi).1⟩))
    let b : Holor ℂ [m₂] := fun idx =>
      match idx with
      | ⟨[j], hj⟩ => p (Sum.inr (Sum.inl (t, ⟨j, (List.forall₂_cons.mp hj).1⟩)))
    let c : Holor ℂ [m₃] := fun idx =>
      match idx with
      | ⟨[k], hk⟩ => p (Sum.inr (Sum.inr (t, ⟨k, (List.forall₂_cons.mp hk).1⟩)))
    Holor.mul a (Holor.mul b (Holor.mul c (fun _ => (1 : ℂ))))
  have hterm_r1 : ∀ t : Fin r, Holor.CPRankMax1 (term t) := fun _ =>
    Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
      (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))
  have hsum : e y = ∑ t : Fin r, term t := by
    funext idx
    obtain ⟨⟨i, j, k⟩, rfl⟩ := (idx3Equiv m₁ m₂ m₃).surjective idx
    have hsum_apply : (∑ t : Fin r, term t) (idx3Equiv m₁ m₂ m₃ (i, j, k)) =
        ∑ t : Fin r, term t (idx3Equiv m₁ m₂ m₃ (i, j, k)) :=
      Finset.sum_apply _ _ _
    rw [hsum_apply]
    have hy_eq : e y (idx3Equiv m₁ m₂ m₃ (i, j, k)) = rankParamMap m₁ m₂ m₃ r p (i, j, k) := by
      rw [← hp]
      exact congrArg (rankParamMap m₁ m₂ m₃ r p) ((idx3Equiv m₁ m₂ m₃).left_inv (i, j, k))
    rw [hy_eq, rankParamMap_eval, show idx3Equiv m₁ m₂ m₃ (i, j, k) = mkIdx3 i j k from rfl]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [term, mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop]
    ring
  have hmax : ∀ S : Finset (Fin r), Holor.CPRankMax S.card (∑ t ∈ S, term t) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Finset.sum_empty]
      exact Holor.CPRankMax.zero
    | insert t S ht ih =>
      rw [Finset.card_insert_of_notMem ht, Finset.sum_insert ht]
      exact Holor.CPRankMax.succ S.card (term t) (∑ x ∈ S, term x) (hterm_r1 t) ih
  have hspec : Holor.CPRankMax r (e y) := by
    rw [hsum]
    simpa [Fintype.card_fin] using hmax Finset.univ
  classical
  exact Nat.find_min' _ hspec


namespace FourSlices

/-- Degree-≤3 Vandermonde evaluation `w 0 + w 1 * x + w 2 * x^2 + w 3 * x^3`. -/
private def eval4 (w : Fin 4 → ℂ) (x : ℂ) : ℂ :=
  w 0 + w 1 * x + w 2 * x ^ 2 + w 3 * x ^ 3

/-- A degree-≤3 polynomial over `ℂ` with four pairwise distinct roots is identically zero. -/
private lemma eq_zero_of_four_roots (w : Fin 4 → ℂ) {x0 x1 x2 x3 : ℂ}
    (h01 : x1 - x0 ≠ 0) (h02 : x2 - x0 ≠ 0) (h03 : x3 - x0 ≠ 0)
    (h12 : x2 - x1 ≠ 0) (h13 : x3 - x1 ≠ 0) (h23 : x3 - x2 ≠ 0)
    (e0 : eval4 w x0 = 0) (e1 : eval4 w x1 = 0)
    (e2 : eval4 w x2 = 0) (e3 : eval4 w x3 = 0) :
    ∀ s : Fin 4, w s = 0 := by
  have d1 : w 1 + w 2 * (x1 + x0) + w 3 * (x1 ^ 2 + x1 * x0 + x0 ^ 2) = 0 := by
    have h : (x1 - x0) * (w 1 + w 2 * (x1 + x0) + w 3 * (x1 ^ 2 + x1 * x0 + x0 ^ 2)) = 0 := by
      unfold eval4 at e0 e1; linear_combination e1 - e0
    exact (mul_eq_zero.mp h).resolve_left h01
  have d2 : w 1 + w 2 * (x2 + x0) + w 3 * (x2 ^ 2 + x2 * x0 + x0 ^ 2) = 0 := by
    have h : (x2 - x0) * (w 1 + w 2 * (x2 + x0) + w 3 * (x2 ^ 2 + x2 * x0 + x0 ^ 2)) = 0 := by
      unfold eval4 at e0 e2; linear_combination e2 - e0
    exact (mul_eq_zero.mp h).resolve_left h02
  have d3 : w 1 + w 2 * (x3 + x0) + w 3 * (x3 ^ 2 + x3 * x0 + x0 ^ 2) = 0 := by
    have h : (x3 - x0) * (w 1 + w 2 * (x3 + x0) + w 3 * (x3 ^ 2 + x3 * x0 + x0 ^ 2)) = 0 := by
      unfold eval4 at e0 e3; linear_combination e3 - e0
    exact (mul_eq_zero.mp h).resolve_left h03
  have q1 : w 2 + w 3 * (x2 + x1 + x0) = 0 := by
    have h : (x2 - x1) * (w 2 + w 3 * (x2 + x1 + x0)) = 0 := by
      linear_combination d2 - d1
    exact (mul_eq_zero.mp h).resolve_left h12
  have q2 : w 2 + w 3 * (x3 + x1 + x0) = 0 := by
    have h : (x3 - x1) * (w 2 + w 3 * (x3 + x1 + x0)) = 0 := by
      linear_combination d3 - d1
    exact (mul_eq_zero.mp h).resolve_left h13
  have hw3 : w 3 = 0 := by
    have h : (x3 - x2) * w 3 = 0 := by linear_combination q2 - q1
    exact (mul_eq_zero.mp h).resolve_left h23
  have hw2 : w 2 = 0 := by linear_combination q1 - (x2 + x1 + x0) * hw3
  have hw1 : w 1 = 0 := by
    linear_combination d1 - (x1 + x0) * hw2 - (x1 ^ 2 + x1 * x0 + x0 ^ 2) * hw3
  have hw0 : w 0 = 0 := by
    unfold eval4 at e0
    linear_combination e0 - x0 * hw1 - x0 ^ 2 * hw2 - x0 ^ 3 * hw3
  intro s
  fin_cases s
  · exact hw0
  · exact hw1
  · exact hw2
  · exact hw3

private lemma natCast_sub_ne_zero {a b : ℕ} (h : a ≠ b) : ((b : ℂ) - (a : ℂ)) ≠ 0 := by
  intro heq
  have : (b : ℂ) = (a : ℂ) := sub_eq_zero.mp heq
  exact h (Nat.cast_injective this.symm)

/-- Explicit base point for `4 × m × m` at rank `r = 2m - 1`:
- Group 1 (`t < m`): `a_t = (1, t, t^2, t^3)`, `b_t = e_t`, `c_t = e_t`.
- Group 2 (`t = m + l`, `0 ≤ l ≤ m - 2`):
  `a_t = (1, m+l, (m+l)^2, (m+l)^3)`, `b_t = e_l + e_{m-1}`, `c_t = e_{l+1} + e_0`. -/
private def fourBase (m : ℕ) : ParamIdx 4 m m (2 * m - 1) → ℂ := fun
  | Sum.inl (t, s) => ((t.val : ℂ) ^ s.val)
  | Sum.inr (Sum.inl (t, i)) =>
      if t.val < m then
        if i.val = t.val then 1 else 0
      else
        (if i.val = t.val - m then (1 : ℂ) else 0) + (if i.val = m - 1 then 1 else 0)
  | Sum.inr (Sum.inr (t, j)) =>
      if t.val < m then
        if j.val = t.val then 1 else 0
      else
        (if j.val = t.val - m + 1 then (1 : ℂ) else 0) + (if j.val = 0 then 1 else 0)

private lemma rankParamDeriv_fourBase_surjective {m : ℕ} (hm : 3 ≤ m) :
    Function.Surjective (rankParamDeriv (fourBase m)) := by
  let r := 2 * m - 1
  let p₀ := fourBase m
  let D := rankParamDeriv p₀
  let L := rankParamDerivLin p₀
  have hD_eq : (D : (ParamIdx 4 m m r → ℂ) → (TensorIdx 4 m m → ℂ)) = L := rfl
  rw [hD_eq, ← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range L)
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot] at hK
    exact hne (by simpa using hK.sup_eq_top)
  obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
  let projK : (TensorIdx 4 m m → ℂ) →ₗ[ℂ] K :=
    Submodule.projectionOnto K (LinearMap.range L) hK.symm
  have hprojK_L : ∀ v, projK (L v) = 0 := fun v =>
    Submodule.projectionOnto_apply_right hK.symm ⟨L v, ⟨v, rfl⟩⟩
  have hprojK_w : projK w = ⟨w, hwK⟩ :=
    Submodule.projectionOnto_apply_left hK.symm ⟨w, hwK⟩
  have hprojK_w_ne : projK w ≠ 0 := by
    intro h0
    rw [hprojK_w] at h0
    exact hw0 (congrArg Subtype.val h0)
  obtain ⟨φ, hφw⟩ : ∃ φ : K →ₗ[ℂ] ℂ, φ (projK w) ≠ 0 := by
    obtain ⟨idx, hidx⟩ : ∃ idx : TensorIdx 4 m m, w idx ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw0 (funext hall)
    refine ⟨(LinearMap.proj idx).comp K.subtype, ?_⟩
    simpa [hprojK_w] using hidx
  let ψ : (TensorIdx 4 m m → ℂ) →ₗ[ℂ] ℂ := φ.comp projK
  have hψ_L : ∀ v, ψ (L v) = 0 := fun v => by simp [ψ, hprojK_L v]
  have hψ_w : ψ w ≠ 0 := hφw
  let c : Fin 4 → Fin m → Fin m → ℂ := fun s i j =>
    ψ (Pi.single (s, i, j) (1 : ℂ))
  have hψ_eq : ∀ y : TensorIdx 4 m m → ℂ,
      ψ y = ∑ s : Fin 4, ∑ i : Fin m, ∑ j : Fin m, y (s, i, j) * c s i j := by
    intro y
    have hy : y = ∑ p : TensorIdx 4 m m, y p • Pi.single p (1 : ℂ) := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rfl
  -- Extract the three orthogonality families for every t ∈ Fin r
  have hortho_a : ∀ (t : Fin r) (s : Fin 4),
      ∑ i : Fin m, ∑ j : Fin m,
        p₀ (Sum.inr (Sum.inl (t, i))) * p₀ (Sum.inr (Sum.inr (t, j))) * c s i j = 0 := by
    intro t s
    have h0 := hψ_L (Pi.single (Sum.inl (t, s)) (1 : ℂ))
    rw [hψ_eq] at h0
    have hsimp : ∑ s' : Fin 4, ∑ i : Fin m, ∑ j : Fin m,
        L (Pi.single (Sum.inl (t, s)) (1 : ℂ)) (s', i, j) * c s' i j =
        ∑ i : Fin m, ∑ j : Fin m,
          p₀ (Sum.inr (Sum.inl (t, i))) * p₀ (Sum.inr (Sum.inr (t, j))) * c s i j := by
      rw [Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single t]
        · simp
        · intro t' _ ht'
          simp [ht']
        · intro ht; exact absurd (Finset.mem_univ t) ht
      · intro s' _ hs'
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        have : ∑ t' : Fin r,
            ((Pi.single (Sum.inl (t, s)) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inl (t', s')) *
              p₀ (Sum.inr (Sum.inl (t', i))) * p₀ (Sum.inr (Sum.inr (t', j))) +
             p₀ (Sum.inl (t', s')) *
              (Pi.single (Sum.inl (t, s)) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inl (t', i))) *
              p₀ (Sum.inr (Sum.inr (t', j))) +
             p₀ (Sum.inl (t', s')) * p₀ (Sum.inr (Sum.inl (t', i))) *
              (Pi.single (Sum.inl (t, s)) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inr (t', j)))) = 0 := by
          refine Finset.sum_eq_zero fun t' _ => ?_
          simp [hs']
        rw [this, zero_mul]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [← hsimp]; exact h0
  have hortho_b : ∀ (t : Fin r) (i : Fin m),
      ∑ s : Fin 4, ∑ j : Fin m,
        p₀ (Sum.inl (t, s)) * p₀ (Sum.inr (Sum.inr (t, j))) * c s i j = 0 := by
    intro t i
    have h0 := hψ_L (Pi.single (Sum.inr (Sum.inl (t, i))) (1 : ℂ))
    rw [hψ_eq] at h0
    have hsimp : ∑ s : Fin 4, ∑ i' : Fin m, ∑ j : Fin m,
        L (Pi.single (Sum.inr (Sum.inl (t, i))) (1 : ℂ)) (s, i', j) * c s i' j =
        ∑ s : Fin 4, ∑ j : Fin m,
          p₀ (Sum.inl (t, s)) * p₀ (Sum.inr (Sum.inr (t, j))) * c s i j := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single t]
        · simp
        · intro t' _ ht'
          simp [ht']
        · intro ht; exact absurd (Finset.mem_univ t) ht
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        have : ∑ t' : Fin r,
            ((Pi.single (Sum.inr (Sum.inl (t, i))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inl (t', s)) *
              p₀ (Sum.inr (Sum.inl (t', i'))) * p₀ (Sum.inr (Sum.inr (t', j))) +
             p₀ (Sum.inl (t', s)) *
              (Pi.single (Sum.inr (Sum.inl (t, i))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inl (t', i'))) *
              p₀ (Sum.inr (Sum.inr (t', j))) +
             p₀ (Sum.inl (t', s)) * p₀ (Sum.inr (Sum.inl (t', i'))) *
              (Pi.single (Sum.inr (Sum.inl (t, i))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inr (t', j)))) = 0 := by
          refine Finset.sum_eq_zero fun t' _ => ?_
          simp [hi']
        rw [this, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [← hsimp]; exact h0
  have hortho_c : ∀ (t : Fin r) (j : Fin m),
      ∑ s : Fin 4, ∑ i : Fin m,
        p₀ (Sum.inl (t, s)) * p₀ (Sum.inr (Sum.inl (t, i))) * c s i j = 0 := by
    intro t j
    have h0 := hψ_L (Pi.single (Sum.inr (Sum.inr (t, j))) (1 : ℂ))
    rw [hψ_eq] at h0
    have hsimp : ∑ s : Fin 4, ∑ i : Fin m, ∑ j' : Fin m,
        L (Pi.single (Sum.inr (Sum.inr (t, j))) (1 : ℂ)) (s, i, j') * c s i j' =
        ∑ s : Fin 4, ∑ i : Fin m,
          p₀ (Sum.inl (t, s)) * p₀ (Sum.inr (Sum.inl (t, i))) * c s i j := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single t]
        · simp
        · intro t' _ ht'
          simp [ht']
        · intro ht; exact absurd (Finset.mem_univ t) ht
      · intro j' _ hj'
        simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        have : ∑ t' : Fin r,
            ((Pi.single (Sum.inr (Sum.inr (t, j))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inl (t', s)) *
              p₀ (Sum.inr (Sum.inl (t', i))) * p₀ (Sum.inr (Sum.inr (t', j'))) +
             p₀ (Sum.inl (t', s)) *
              (Pi.single (Sum.inr (Sum.inr (t, j))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inl (t', i))) *
              p₀ (Sum.inr (Sum.inr (t', j'))) +
             p₀ (Sum.inl (t', s)) * p₀ (Sum.inr (Sum.inl (t', i))) *
              (Pi.single (Sum.inr (Sum.inr (t, j))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inr (t', j')))) = 0 := by
          refine Finset.sum_eq_zero fun t' _ => ?_
          simp [hj']
        rw [this, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hsimp]; exact h0
  -- Convenience shorthand: P i j x = eval4 (fun s => c s i j) x
  let P : Fin m → Fin m → ℂ → ℂ := fun i j x => eval4 (fun s => c s i j) x
  have hP_eq : ∀ (i j : Fin m) (x : ℂ),
      ∑ s : Fin 4, x ^ s.val * c s i j = P i j x := by
    intro i j x
    simp [P, eval4, Fin.sum_univ_four]
    ring
  -- Group 1 equations (k : Fin m):
  -- (1) Diagonal vanishes: c s k k = 0
  have hdiag : ∀ (k : Fin m) (s : Fin 4), c s k k = 0 := by
    intro k s
    have h := hortho_a ⟨k.val, by omega⟩ s
    have h1 : ∀ i : Fin m, p₀ (Sum.inr (Sum.inl (⟨k.val, by omega⟩, i))) =
        if i = k then 1 else 0 := by
      intro i; simp [p₀, fourBase, k.isLt, Fin.ext_iff]
    have h2 : ∀ j : Fin m, p₀ (Sum.inr (Sum.inr (⟨k.val, by omega⟩, j))) =
        if j = k then 1 else 0 := by
      intro j; simp [p₀, fourBase, k.isLt, Fin.ext_iff]
    simp only [h1, h2] at h
    simpa using h
  have hPdiag : ∀ (k : Fin m) (x : ℂ), P k k x = 0 := by
    intro k x; simp [P, eval4, hdiag k]
  -- (2) Column root: P i k k = 0
  have hcol : ∀ (i k : Fin m), P i k (k.val : ℂ) = 0 := by
    intro i k
    have h := hortho_b ⟨k.val, by omega⟩ i
    have h2 : ∀ j : Fin m, p₀ (Sum.inr (Sum.inr (⟨k.val, by omega⟩, j))) =
        if j = k then 1 else 0 := by
      intro j; simp [p₀, fourBase, k.isLt, Fin.ext_iff]
    simp only [h2] at h
    have h' : ∑ s : Fin 4, (k.val : ℂ) ^ s.val * c s i k = 0 := by
      simpa [p₀, fourBase] using h
    rwa [hP_eq] at h'
  -- (3) Row root: P k j k = 0
  have hrow : ∀ (k j : Fin m), P k j (k.val : ℂ) = 0 := by
    intro k j
    have h := hortho_c ⟨k.val, by omega⟩ j
    have h1 : ∀ i : Fin m, p₀ (Sum.inr (Sum.inl (⟨k.val, by omega⟩, i))) =
        if i = k then 1 else 0 := by
      intro i; simp [p₀, fourBase, k.isLt, Fin.ext_iff]
    simp only [h1] at h
    have h' : ∑ s : Fin 4, (k.val : ℂ) ^ s.val * c s k j = 0 := by
      simpa [p₀, fourBase] using h
    rwa [hP_eq] at h'
  -- Group 2 equations (l : ℕ, hl : l + 1 < m):
  let i0 : Fin m := ⟨0, by omega⟩
  let im1 : Fin m := ⟨m - 1, by omega⟩
  -- (4) Group 2 `da`: c s l (l+1) + c s l 0 + c s (m-1) (l+1) + c s (m-1) 0 = 0
  have hg2_a : ∀ (l : ℕ) (hl : l + 1 < m) (s : Fin 4),
      c s ⟨l, by omega⟩ ⟨l + 1, hl⟩ + c s ⟨l, by omega⟩ i0 +
      c s im1 ⟨l + 1, hl⟩ + c s im1 i0 = 0 := by
    intro l hl s
    let t : Fin r := ⟨m + l, by omega⟩
    have h := hortho_a t s
    have hnot : ¬(t.val < m) := by show ¬(m + l < m); omega
    have hsub : t.val - m = l := by show m + l - m = l; omega
    have h1 : ∀ i : Fin m, p₀ (Sum.inr (Sum.inl (t, i))) =
        (if i = ⟨l, by omega⟩ then (1 : ℂ) else 0) + (if i = im1 then 1 else 0) := by
      intro i; simp [p₀, fourBase, hnot, hsub, im1, Fin.ext_iff]
    have h2 : ∀ j : Fin m, p₀ (Sum.inr (Sum.inr (t, j))) =
        (if j = ⟨l + 1, hl⟩ then (1 : ℂ) else 0) + (if j = i0 then 1 else 0) := by
      intro j; simp [p₀, fourBase, hnot, hsub, i0, Fin.ext_iff]
    simp only [h1, h2] at h
    simp only [add_mul, mul_add, one_mul, mul_one, zero_mul, mul_zero, ite_mul, mul_ite,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    linear_combination h
  -- (5) Group 2 `db`: P i (l+1) (m+l) + P i 0 (m+l) = 0
  have hg2_b : ∀ (l : ℕ) (hl : l + 1 < m) (i : Fin m),
      P i ⟨l + 1, hl⟩ ((m + l : ℕ) : ℂ) + P i i0 ((m + l : ℕ) : ℂ) = 0 := by
    intro l hl i
    let t : Fin r := ⟨m + l, by omega⟩
    have h := hortho_b t i
    have hnot : ¬(t.val < m) := by show ¬(m + l < m); omega
    have hsub : t.val - m = l := by show m + l - m = l; omega
    have h2 : ∀ j : Fin m, p₀ (Sum.inr (Sum.inr (t, j))) =
        (if j = ⟨l + 1, hl⟩ then (1 : ℂ) else 0) + (if j = i0 then 1 else 0) := by
      intro j; simp [p₀, fourBase, hnot, hsub, i0, Fin.ext_iff]
    simp only [h2] at h
    have h' : ∑ s : Fin 4, ((m + l : ℕ) : ℂ) ^ s.val * c s i ⟨l + 1, hl⟩ +
        ∑ s : Fin 4, ((m + l : ℕ) : ℂ) ^ s.val * c s i i0 = 0 := by
      simpa [p₀, fourBase, t, mul_add, add_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ] using h
    rwa [hP_eq, hP_eq] at h'
  -- (6) Group 2 `dc`: P l j (m+l) + P (m-1) j (m+l) = 0
  have hg2_c : ∀ (l : ℕ) (hl : l + 1 < m) (j : Fin m),
      P ⟨l, by omega⟩ j ((m + l : ℕ) : ℂ) + P im1 j ((m + l : ℕ) : ℂ) = 0 := by
    intro l hl j
    let t : Fin r := ⟨m + l, by omega⟩
    have h := hortho_c t j
    have hnot : ¬(t.val < m) := by show ¬(m + l < m); omega
    have hsub : t.val - m = l := by show m + l - m = l; omega
    have h1 : ∀ i : Fin m, p₀ (Sum.inr (Sum.inl (t, i))) =
        (if i = ⟨l, by omega⟩ then (1 : ℂ) else 0) + (if i = im1 then 1 else 0) := by
      intro i; simp [p₀, fourBase, hnot, hsub, im1, Fin.ext_iff]
    simp only [h1] at h
    have h' : ∑ s : Fin 4, ((m + l : ℕ) : ℂ) ^ s.val * c s ⟨l, by omega⟩ j +
        ∑ s : Fin 4, ((m + l : ℕ) : ℂ) ^ s.val * c s im1 j = 0 := by
      simpa [p₀, fourBase, t, mul_add, add_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ] using h
    rwa [hP_eq, hP_eq] at h'
  -- Domino Step 1: c s (m-1) 0 = 0 via 4 roots {0, m-1, m, 2m-2}
  have hcorner : ∀ s : Fin 4, c s im1 i0 = 0 := by
    have e0 : P im1 i0 (0 : ℕ) = 0 := hcol im1 i0
    have e1 : P im1 i0 ((m - 1 : ℕ) : ℂ) = 0 := hrow im1 i0
    have e2 : P im1 i0 ((m + 0 : ℕ) : ℂ) = 0 := by
      have h := hg2_c 0 (by omega) i0
      have h00 : P ⟨0, by omega⟩ i0 ((m + 0 : ℕ) : ℂ) = 0 := hPdiag i0 _
      linear_combination h - h00
    have e3 : P im1 i0 ((m + (m - 2) : ℕ) : ℂ) = 0 := by
      have h := hg2_b (m - 2) (by omega) im1
      have h11 : P im1 ⟨m - 2 + 1, by omega⟩ ((m + (m - 2) : ℕ) : ℂ) = 0 := by
        have heq : (⟨m - 2 + 1, by omega⟩ : Fin m) = im1 := Fin.ext (by show m - 2 + 1 = m - 1; omega)
        rw [heq]; exact hPdiag im1 _
      linear_combination h - h11
    exact eq_zero_of_four_roots (fun s => c s im1 i0)
      (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
      (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
      (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
      e0 e1 e2 e3
  have hPcorner : ∀ x : ℂ, P im1 i0 x = 0 := fun x => by simp [P, eval4, hcorner]
  -- Domino Step 2: Column 0 vanishes: c s i 0 = 0 for all i
  have hcol0 : ∀ (i : Fin m) (s : Fin 4), c s i i0 = 0 := by
    intro i
    by_cases hi0 : i.val = 0
    · have : i = i0 := Fin.ext hi0; rw [this]; exact hdiag i0
    · by_cases him1 : i.val = m - 1
      · have : i = im1 := Fin.ext him1; rw [this]; exact hcorner
      · have e0 : P i i0 ((0 : ℕ) : ℂ) = 0 := hcol i i0
        have e1 : P i i0 ((i.val : ℕ) : ℂ) = 0 := hrow i i0
        have e2 : P i i0 ((m + (i.val - 1) : ℕ) : ℂ) = 0 := by
          have h := hg2_b (i.val - 1) (by omega) i
          have hdiag_i : P i ⟨i.val - 1 + 1, by omega⟩ ((m + (i.val - 1) : ℕ) : ℂ) = 0 := by
            have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            rw [heq]; exact hPdiag i _
          linear_combination h - hdiag_i
        have e3 : P i i0 ((m + i.val : ℕ) : ℂ) = 0 := by
          have h := hg2_c i.val (by omega) i0
          have heq : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
          rw [heq, hPcorner] at h
          linear_combination h
        exact eq_zero_of_four_roots (fun s => c s i i0)
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          e0 e1 e2 e3
  have hPcol0 : ∀ (i : Fin m) (x : ℂ), P i i0 x = 0 := fun i x => by simp [P, eval4, hcol0 i]
  -- Domino Step 3: Row m-1 vanishes: c s (m-1) j = 0 for all j
  have hrowLast : ∀ (j : Fin m) (s : Fin 4), c s im1 j = 0 := by
    intro j
    by_cases hj0 : j.val = 0
    · have : j = i0 := Fin.ext hj0; rw [this]; exact hcorner
    · by_cases hjm1 : j.val = m - 1
      · have : j = im1 := Fin.ext hjm1; rw [this]; exact hdiag im1
      · have e0 : P im1 j ((j.val : ℕ) : ℂ) = 0 := hcol im1 j
        have e1 : P im1 j ((m - 1 : ℕ) : ℂ) = 0 := hrow im1 j
        have e2 : P im1 j ((m + (j.val - 1) : ℕ) : ℂ) = 0 := by
          have h := hg2_b (j.val - 1) (by omega) im1
          have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
          rw [heq, hPcorner] at h
          linear_combination h
        have e3 : P im1 j ((m + j.val : ℕ) : ℂ) = 0 := by
          have h := hg2_c j.val (by omega) j
          have hdiag_j : P ⟨j.val, by omega⟩ j ((m + j.val : ℕ) : ℂ) = 0 := by
            have heq : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
            rw [heq]; exact hPdiag j _
          linear_combination h - hdiag_j
        exact eq_zero_of_four_roots (fun s => c s im1 j)
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          e0 e1 e2 e3
  have hProwLast : ∀ (j : Fin m) (x : ℂ), P im1 j x = 0 :=
    fun j x => by simp [P, eval4, hrowLast j]
  -- Domino Step 4: Every entry c s i j = 0
  have hc_zero : ∀ (s : Fin 4) (i j : Fin m), c s i j = 0 := by
    intro s i j
    by_cases hj0 : j.val = 0
    · have : j = i0 := Fin.ext hj0; rw [this]; exact hcol0 i s
    · by_cases him1 : i.val = m - 1
      · have : i = im1 := Fin.ext him1; rw [this]; exact hrowLast j s
      · by_cases hij : i = j
        · rw [hij]; exact hdiag j s
        · by_cases hstep : j.val = i.val + 1
          · have h := hg2_a i.val (by omega) s
            have hi_eq : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
            have hj_eq : (⟨i.val + 1, by omega⟩ : Fin m) = j := Fin.ext hstep.symm
            rw [hi_eq, hj_eq, hcol0 i s, hrowLast j s, hcorner s] at h
            linear_combination h
          · have e0 : P i j ((i.val : ℕ) : ℂ) = 0 := hrow i j
            have e1 : P i j ((j.val : ℕ) : ℂ) = 0 := hcol i j
            have e2 : P i j ((m + i.val : ℕ) : ℂ) = 0 := by
              have h := hg2_c i.val (by omega) j
              have hi_eq : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
              rw [hi_eq, hProwLast] at h
              linear_combination h
            have e3 : P i j ((m + (j.val - 1) : ℕ) : ℂ) = 0 := by
              have h := hg2_b (j.val - 1) (by omega) i
              have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              rw [hj_eq, hPcol0] at h
              linear_combination h
            have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
            exact eq_zero_of_four_roots (fun s' => c s' i j)
              (natCast_sub_ne_zero hij_val) (natCast_sub_ne_zero (by omega))
              (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
              (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
              e0 e1 e2 e3 s
  -- Contradiction with ψ w ≠ 0
  have hψw0 : ψ w = 0 := by
    rw [hψ_eq]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => by rw [hc_zero s i j, mul_zero]
  exact hψ_w hψw0

end FourSlices

end Helpers

/-- The generic rank of a $4 \times m \times m$ tensor is $\lceil 4m^2 / (2m + 2) \rceil$
[Fri12, (5.7)]. This is the case $(4, m, m)$ of `isGenericRank_of_le_critical`, settled in
[AOP09]; see [BFZ24, Section 4.5]. -/
theorem isGenericRank_four {m : ℕ} (hm : 3 ≤ m) :
    IsGenericRank [4, m, m] (4 * m ^ 2 ⌈/⌉ (2 * m + 2)) := by
  have hceil : 4 * m ^ 2 ⌈/⌉ (2 * m + 2) = 2 * m - 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hnum : 4 * m ^ 2 + (2 * m + 2) - 1 = (2 * m + 2) * (2 * m - 1) + 3 := by
      have : 4 * m ^ 2 + 2 * m + 1 = (2 * m + 2) * (2 * m - 1) + 3 := by
        zify [show 1 ≤ 2 * m by omega]
        ring
      omega
    rw [hnum, Nat.mul_add_div (by omega : 0 < 2 * m + 2)]
    have hrem : 3 / (2 * m + 2) = 0 := Nat.div_eq_of_lt (by omega)
    omega
  rw [hceil]
  have hdim : (2 * m - 2) * (4 - 1 + (m - 1) + m) < 4 * m * m := by
    zify [show 2 ≤ 2 * m by omega, show 1 ≤ m by omega]
    nlinarith
  obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁_gt⟩ :=
    dense_open_cprank_gt_of_dim_lt (m₁ := 4) (m₂ := m) (m₃ := m) (r := 2 * m - 2)
      (by omega) (by omega) hdim
  obtain ⟨U₂, hU₂_open, hU₂_dense, hU₂_le⟩ :=
    dense_open_cprank_le_of_surjective_deriv (FourSlices.fourBase m) (FourSlices.rankParamDeriv_fourBase_surjective hm)
  refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open,
    hU₁_dense.inter_of_isOpen_left hU₂_dense hU₁_open, ?_⟩
  intro T ⟨hT1, hT2⟩
  have hgt := hU₁_gt T hT1
  have hle := hU₂_le T hT2
  omega

end Arxiv.Arxiv0805_3777
