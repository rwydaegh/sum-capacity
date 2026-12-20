import Letters.CenterChannel
import Letters.ChannelLocalization
import Letters.ConditionalShift

/-! The two receiver marginals on the product of the two vector
laws with a standard Gaussian. Both tests can use the same noise,
because each divergence concerns only one output. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory InformationTheory

variable {n K N : ℕ} {a b : ℝ}

private theorem pull_indep {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : Ω → Θ} (hT : MeasurePreserving T μ ν)
    {A B : Θ → Space n} (hA : Measurable A) (hB : Measurable B) (hi : IndepFun A B ν) :
    IndepFun (A ∘ T) (B ∘ T) μ := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (hA.comp hT.measurable).aemeasurable
    (hB.comp hT.measurable).aemeasurable).mpr
  change μ.map ((fun z => (A z, B z)) ∘ T) = _
  rw [← Measure.map_map (hA.prodMk hB) hT.measurable, ← Measure.map_map hA hT.measurable,
    ← Measure.map_map hB hT.measurable, hT.map_eq]
  exact hi.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable

private theorem indep_rest {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → Space n} {Y : Θ → Space n} (hX : Measurable X) (hY : Measurable Y) :
    IndepFun (fun w => X w.1.1) (fun w => Y w.1.2 + w.2)
      ((μ.prod ν).prod (stdGaussian (Space n))) := by
  have hm : Measurable (fun w : Θ × Space n => Y w.1 + w.2) :=
    (hY.comp measurable_fst).add measurable_snd
  have hp : MeasurePreserving MeasurableEquiv.prodAssoc
      ((μ.prod ν).prod (stdGaussian (Space n))) (μ.prod (ν.prod (stdGaussian (Space n)))) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  exact pull_indep hp (hX.comp measurable_fst) (hm.comp measurable_snd)
    (indepFun_prod hX hm)

private theorem swap_inputs (x y : Input n) :
    MeasurePreserving (Prod.map Prod.swap id)
      ((x.μ.prod y.μ).prod (stdGaussian (Space n)))
      ((y.μ.prod x.μ).prod (stdGaussian (Space n))) := by
  refine ⟨measurable_swap.prodMap measurable_id, ?_⟩
  rw [← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap, Measure.map_id]

/-- Receiver two on the same input space as receiver one. -/
theorem law_swap (b : ℝ) (x y : Input n) :
    ((x.μ.prod y.μ).prod (stdGaussian (Space n))).map
      (fun w => y.X w.1.2 + b • x.X w.1.1 + w.2) = OutputDivergence.law b y x := by
  have hm : Measurable (fun w : (y.Ω × x.Ω) × Space n =>
      y.X w.1.1 + b • x.X w.1.2 + w.2) :=
    (((y.measurable_X.comp measurable_fst).comp measurable_fst).add
      (((x.measurable_X.comp measurable_snd).comp measurable_fst).const_smul b)).add
        measurable_snd
  rw [OutputDivergence.law, ← (swap_inputs x y).map_eq,
    Measure.map_map hm (swap_inputs x y).measurable]
  rfl

/-- A common sample space, also when the underlying input spaces vary
with the public state or the power index. -/
abbrev ClipSample (n : ℕ) := (Space n × Space n) × Space n

def clipLaw (x y : Input n) : Measure (ClipSample n) :=
  ((x.μ.map x.X).prod (y.μ.map y.X)).prod (stdGaussian (Space n))

private theorem draw_preserving (x y : Input n) :
    MeasurePreserving (Prod.map (Prod.map x.X y.X) id)
      ((x.μ.prod y.μ).prod (stdGaussian (Space n))) (clipLaw x y) := by
  have hm := x.measurable_X.prodMap y.measurable_X
  refine ⟨hm.prodMap measurable_id, ?_⟩
  rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id, clipLaw,
    Measure.map_prod_map _ _ x.measurable_X y.measurable_X]

instance clipLaw_probability (x y : Input n) : IsProbabilityMeasure (clipLaw x y) :=
  by
    rw [← (draw_preserving x y).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (draw_preserving x y).measurable.aemeasurable).mpr
      inferInstance

private theorem marginal_probability (x : Input n) : IsProbabilityMeasure (x.μ.map x.X) :=
  (Measure.isProbabilityMeasure_map_iff x.measurable_X.aemeasurable).mpr inferInstance

private theorem centered_marginal (x : Input n) (hx : (∫ w, x.X w ∂x.μ) = 0) :
    Integrable (fun z => z) (x.μ.map x.X) ∧ (∫ z, z ∂x.μ.map x.X) = 0 := by
  have hm := x.measurable_X.aemeasurable (μ := x.μ)
  exact ⟨(integrable_map_measure aestronglyMeasurable_id hm).mpr
    (x.memLp_two.integrable (by simp)), (integral_map hm aestronglyMeasurable_id).trans hx⟩

private theorem add_noise {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Space n} (hi : Integrable X μ)
    (hz : (∫ w, X w ∂μ) = 0) :
    Integrable (fun w => X w.1 + w.2) (μ.prod (stdGaussian (Space n))) ∧
    (∫ w, X w.1 + w.2 ∂μ.prod (stdGaussian (Space n))) = 0 := by
  have hn : Integrable (fun z => z) (stdGaussian (Space n)) := IsGaussian.integrable_id
  have h₁ := hi.comp_fst (stdGaussian (Space n))
  have h₂ := hn.comp_snd μ
  refine ⟨h₁.fun_add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_fun_fst X, integral_fun_snd (fun z => z),
    hz, integral_id_stdGaussian, smul_zero, smul_zero, add_zero]

/-- The state used by the clipping and moment-recovery estimates. The
letter dimension is n, while N is the power index. -/
def clippingState (hN : 12 ≤ N) (x y : Input n)
    (hx : (∫ w, x.X w ∂x.μ) = 0) (hy : (∫ w, y.X w ∂y.μ) = 0)
    (h : OutputBounds a b (Comparison.P K N) (Comparison.Q K N) x y) :
    ClippedChannel.State (Space n) (ClipSample n) K a b := by
  let μ := x.μ.map x.X
  let ν := y.μ.map y.X
  let γ := stdGaussian (Space n)
  letI : IsProbabilityMeasure μ := marginal_probability x
  letI : IsProbabilityMeasure ν := marginal_probability y
  have ha := centered_marginal x hx
  have hb := centered_marginal y hy
  have h₁ := add_noise (X := fun w : Space n × Space n => a • w.2)
    ((hb.1.comp_snd μ).fun_smul a) (by
      rw [integral_smul, integral_fun_snd (fun z => z), hb.2, smul_zero, smul_zero])
  have h₂ := add_noise (X := fun w : Space n × Space n => w.1) (ha.1.comp_fst ν) (by
    rw [integral_fun_fst (fun z => z), ha.2, smul_zero])
  have hswap : MeasurePreserving (Prod.map Prod.swap id)
      ((μ.prod ν).prod γ) ((ν.prod μ).prod γ) := by
    refine ⟨measurable_swap.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap, Measure.map_id]
  have hpair : IndepFun (fun w : ClipSample n => (w.1.1, w.1.2)) Prod.snd
      ((μ.prod ν).prod γ) := indepFun_prod measurable_id measurable_id
  refine ⟨N, hN, clipLaw x y, inferInstance,
    fun w => w.1.1, fun w => w.1.2, Prod.snd, Prod.snd,
    measurable_fst.comp measurable_fst, measurable_snd.comp measurable_fst,
    measurable_snd, measurable_snd, ?_, ?_, ?_, hpair, hpair, ?_, ?_,
    h₁.1, h₂.1, h₁.2, h₂.2, ?_, ?_⟩
  · exact (measurePreserving_snd (μ := μ.prod ν) (ν := γ)).hasLaw
  · exact (measurePreserving_snd (μ := μ.prod ν) (ν := γ)).hasLaw
  · exact pull_indep (measurePreserving_fst (μ := μ.prod ν) (ν := γ))
      measurable_fst measurable_snd (indepFun_prod measurable_id measurable_id)
  · exact indep_rest (μ := μ) (ν := ν) measurable_id (measurable_id.const_smul a)
  · exact pull_indep hswap (measurable_fst.comp measurable_fst)
      ((measurable_snd.comp measurable_fst).add measurable_snd)
      (indep_rest measurable_id measurable_id)
  · rw [← (draw_preserving x y).map_eq,
      Measure.map_map (by fun_prop) (draw_preserving x y).measurable]
    exact h.first
  · rw [← (draw_preserving x y).map_eq,
      Measure.map_map (by fun_prop) (draw_preserving x y).measurable]
    have h' := h.second
    rw [← law_swap] at h'
    exact h'

/-- For a finite second input the index on the common sample space has
exactly its original probability vector. Repeated values are merged. -/
theorem finite_index (x y : Input n) (hy : (Set.range y.X).Finite) :
    ∃ I : ClipSample n → Set.range y.X, Measurable I ∧
      (clipLaw x y).map I = y.μ.map (Set.rangeFactorization y.X) ∧
      ∀ᵐ w ∂clipLaw x y, w.1.2 = (I w).val := by
  let : Nonempty y.Ω := nonempty_of_isProbabilityMeasure y.μ
  let := marginal_probability x
  let := marginal_probability y
  obtain ⟨f, hf, he⟩ := hy.measurableSet.exists_measurable_proj (Set.range_nonempty y.X)
  have hp : MeasurePreserving (fun w : ClipSample n => w.1.2) (clipLaw x y) (y.μ.map y.X) :=
    measurePreserving_snd.comp measurePreserving_fst
  have hY : f ∘ y.X = Set.rangeFactorization y.X :=
    funext fun w => he (Set.rangeFactorization y.X w)
  refine ⟨f ∘ (fun w => w.1.2), hf.comp hp.measurable, ?_, ?_⟩
  · rw [← Measure.map_map hf hp.measurable, hp.map_eq, Measure.map_map hf y.measurable_X, hY]
  · have hs : ∀ᵐ z ∂y.μ.map y.X, z = (f z).val := by
      apply (ae_map_iff y.measurable_X.aemeasurable
        (measurableSet_eq_fun measurable_id (measurable_subtype_coe.comp hf))).mpr
      exact ae_of_all _ fun w => congrArg Subtype.val (congrFun hY w).symm
    exact hp.quasiMeasurePreserving.ae hs

section Shift

open Filter Entropy ShiftLaw Comparison

/-- All orthogonal splits of the original letter, and any finite mixture
of equal-variance components at each value of the conditioning label. -/
def ShiftEstimate (a : ℝ) (K N : ℕ) (y : Input n) (hy : (Set.range y.X).Finite) : Prop :=
  let _ := hy.fintype
  let p := Smoothed.law y.μ (Set.rangeFactorization y.X)
  ∀ σ : ℝ, |σ| = 1 → ∀ k : Fin (n + 1),
    ∀ (U : Space n ≃ₗᵢ[ℝ] WithLp 2 (Space (n - k.val) × Space k.val)),
    ∀ (s : ℝ), 1 ≤ s → ∀ (W β : Type) [Fintype W] [Fintype β]
      (r : Law W) (q : W → Law β) (v : W → β → Space n),
      let z := fun i : Set.range y.X => (σ * a^2) • i.val
      let J := ∑ w, r.prob w * projectedFisher U s (q w) (v w)
      let ell := a^2 * Q K N * J / n
      2 / (n : ℝ) * (∑ w, r.prob w * observedInfo U s p z (q w) (v w)) ≤
        a^2 * (1+1/(K:ℝ)^3) * ell + P K N ^ (-0.15 : ℝ) / n

private structure Trial (n K : ℕ) (a b : ℝ) where
  N : ℕ
  hN : 12 ≤ N
  x : Input n
  y : Input n
  hx : (∫ w, x.X w ∂x.μ) = 0
  hy : (∫ w, y.X w ∂y.μ) = 0
  finite : (Set.range y.X).Finite
  bounds : OutputBounds a b (P K N) (Q K N) x y
  σ : ℝ
  sign : |σ| = 1

/-- For each fixed letter dimension one threshold works for all input
laws, all finite alphabets, both shift signs and every projection rank.
Only the weaker input needs a finite range. -/
theorem shift_from_channel (hK : 4194304 ≤ K) (hd : 128 * n ≤ K)
    (hg : 1 / 4 ≤ a ^ 2) (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ x y : Input n,
      (∫ w, x.X w ∂x.μ) = 0 → (∫ w, y.X w ∂y.μ) = 0 →
      ∀ hy : (Set.range y.X).Finite, OutputBounds a b (P K N) (Q K N) x y →
        ShiftEstimate a K N y hy := by
  let T := Trial n K a b
  let D := fun t : T => clippingState t.hN t.x t.y t.hx t.hy t.bounds
  let l := comap (fun t : T => t.N) atTop
  let _ : ∀ t : T, Fintype (Set.range t.y.X) := fun t => t.finite.fintype
  choose I hI hmap hi using fun t : T => finite_index t.x t.y t.finite
  have hn : Tendsto (fun t => ((D t).n : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_comap (f := fun t : T => t.N))
  have hs := all_ranks_from_outputs D hK (by simpa [Space] using hd) hg ha hb hn
    (σ := fun t => t.σ) (fun t => t.sign) I (fun _ => Subtype.val) hI hi
  have hlaw (t : T) : (D t).law.map (I t) = t.y.μ.map (Set.rangeFactorization t.y.X) := hmap t
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  rw [hdim] at hs
  simp only [hlaw] at hs
  filter_upwards [eventually_comap.mp hs, eventually_ge_atTop 12] with N h hN
  intro x y hx hy hf ho σ hσ
  exact h ⟨N, hN, x, y, hx, hy, hf, ho, σ, hσ⟩ rfl

open Letters.Localization Sharp Price

/-- A single power threshold covers every length through d and every
high-price state at those lengths. Given nonnegativity of the private
gap, neither an output estimate nor a covariance hypothesis is needed. -/
theorem high_price_shift {d : ℕ} {g η : ℝ} (hK : 4194304 ≤ K) (hd : 128 * d ≤ K)
    (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hη : 0 ≤ η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ d → ∀ x y : Input n,
      (∫ w, x.X w ∂x.μ) = 0 → (∫ w, y.X w ∂y.μ) = 0 →
      ∀ hy : (Set.range y.X).Finite,
        let p := P K N
        let q := Q K N
        let r := rows a b x y
        0 ≤ OutputDivergence.gap g a b x y →
        Λ g p q x.power y.power - 5 * C g / p ≤ F g η q r.S r.T r.D →
        OutputDivergence.loss a x y (B₁ g p q) + OutputDivergence.loss b y x (B₂ g p q) +
            OutputDivergence.gap g a b x y ≤ lossCoeff g η * Real.log p / q ∧
        OutputBounds a b p q x y ∧
        ‖p⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ +
          ‖q⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ p ^ (-(9:ℝ) / 20) ∧
        ShiftEstimate a K N y hy := by
  have hs := eventually_all.mpr fun i : Fin (d + 1) =>
    shift_from_channel (n := i.val) hK (by omega) (hg.trans_eq ha.symm)
      (ha.trans_lt hg1) (hb.trans_lt hg1)
  have hg' : 0 < g := lt_of_lt_of_le (by norm_num) hg
  filter_upwards [hs, eventually_regime (g := g) η (show 60 ≤ K by omega)] with N hu hr
  intro n hn hnd x y hx hy hf p q r hΔ hh
  obtain ⟨hl, ho, hv⟩ := localize hn (show n ≤ K by omega) ha hb hg' hg1 hη hr x y hx hy hΔ hh
  exact ⟨hl, ho, hv, hu ⟨n, by omega⟩ x y hx hy hf ho⟩

end Shift

end Letters.Channel
