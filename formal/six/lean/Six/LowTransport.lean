import Six.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.Semicontinuity.Basic

/-! # Optimal transport with a prescribed independent marginal

A plan on `((Z,W),N)` keeps the joint observation law and requires that
`(W,N)` have the prescribed product law. Its cost involves only `Z` and
`N`. There is no moment restriction on the conditioning observation `W`.
-/

noncomputable section
namespace Six.LowTransport
open MeasureTheory ProbabilityTheory Letters.Channel Letters.Channel.GaussianInputs
open scoped ENNReal NNReal BoundedContinuousFunction

section Lower

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Lower semicontinuity in the weak topology, by bounded truncation. -/
theorem lower_lintegral {f : X → ℝ≥0} (hf : Continuous f) :
    LowerSemicontinuous (fun m : ProbabilityMeasure X => ∫⁻ x, (f x : ℝ≥0∞) ∂m) := by
  let g (n : ℕ) : X →ᵇ ℝ≥0 :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => min (f x) (n : ℝ≥0), hf.min continuous_const⟩
      n (by
        intro x y
        change dist (min (f x) (n : ℝ≥0)) (min (f y) (n : ℝ≥0)) ≤ (n : ℝ)
        have h (x : X) : (↑(min (f x) (n : ℝ≥0)) : ℝ) ≤ n := by
          exact_mod_cast min_le_right (f x) (n : ℝ≥0)
        change dist (↑(min (f x) (n : ℝ≥0)) : ℝ) (↑(min (f y) (n : ℝ≥0)) : ℝ) ≤ _
        rw [Real.dist_eq, abs_le]
        exact ⟨neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_of_le (NNReal.coe_nonneg _) (h y)),
          sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (h x) (NNReal.coe_nonneg _))⟩)
  have hg (x : X) : (f x : ℝ≥0∞) = ⨆ n, (g n x : ℝ≥0∞) := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.coe_le_coe.mpr (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (f x)
    refine le_iSup_of_le n (ENNReal.coe_le_coe.mpr ?_)
    exact le_min le_rfl hn
  have he : (fun m : ProbabilityMeasure X => ∫⁻ x, (f x : ℝ≥0∞) ∂m) =
      fun m : ProbabilityMeasure X => ⨆ n, ∫⁻ x, (g n x : ℝ≥0∞) ∂m := by
    funext m
    simp_rw [hg]
    exact lintegral_iSup (fun n => (ENNReal.continuous_coe.comp (g n).continuous).measurable)
      (fun i j hij x => ENNReal.coe_le_coe.mpr (min_le_min_left _ (Nat.cast_le.mpr hij)))
  rw [he]
  exact lowerSemicontinuous_iSup fun n =>
    (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (g n)).lowerSemicontinuous

end Lower

variable {E W : Type*} [MeasurableSpace E] [MeasurableSpace W]

/-- Admissibility fixes both overlapping marginal laws. -/
structure Plan (μ : Measure (E × W)) (ν : Measure E) (π : Measure ((E × W) × E)) : Prop where
  obs : π.fst = μ
  independent : π.map (Prod.map Prod.snd id) = μ.snd.prod ν

variable {μ : Measure (E × W)} {ν : Measure E} {π : Measure ((E × W) × E)}

theorem Plan.target [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Plan μ ν π) : π.snd = ν := by
  have he := congrArg Measure.snd h.independent
  rw [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd
    (measurable_snd.prodMap measurable_id)] at he
  exact he

theorem independent_plan (μ : Measure (E × W)) (ν : Measure E) [IsProbabilityMeasure ν] :
    Plan μ ν (μ.prod ν) := by
  refine ⟨Measure.fst_prod, ?_⟩
  rw [← Measure.map_prod_map μ ν measurable_snd measurable_id, Measure.map_id]
  rfl

variable [NormedAddCommGroup E] [PolishSpace E] [BorelSpace E]
  [TopologicalSpace W] [PolishSpace W] [BorelSpace W]

/-- The constraint set is weakly compact. -/
theorem compact_plans (μ : Measure (E × W)) (ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCompact {m : ProbabilityMeasure ((E × W) × E) | Plan μ ν m} := by
  let S := {m : ProbabilityMeasure ((E × W) × E) | Plan μ ν m}
  have closed : IsClosed S := by
    have he : S =
        {m | m.map Prod.fst = (⟨μ, inferInstance⟩ : ProbabilityMeasure (E × W))} ∩
        {m | m.map (Prod.map Prod.snd id) =
          (⟨μ.snd.prod ν, inferInstance⟩ : ProbabilityMeasure (W × E))} := by
      ext m
      change Plan μ ν m ↔ _ ∧ _
      exact ⟨fun h => ⟨ProbabilityMeasure.toMeasure_injective h.obs,
        ProbabilityMeasure.toMeasure_injective h.independent⟩, fun h =>
        ⟨congrArg ProbabilityMeasure.toMeasure h.1, congrArg ProbabilityMeasure.toMeasure h.2⟩⟩
    rw [he]
    apply IsClosed.inter
    · exact isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst)
    · exact isClosed_singleton.preimage
        (ProbabilityMeasure.continuous_map (continuous_snd.prodMap continuous_id))
  have ht : IsTightMeasureSet {((m : ProbabilityMeasure ((E × W) × E)) : Measure ((E × W) × E)) | m ∈ S} := by
    apply IsTightMeasureSet.prodMk
    · refine (isTightMeasureSet_singleton (μ := μ)).subset ?_
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact (show Plan μ ν m from hm).obs
    · refine (isTightMeasureSet_singleton (μ := ν)).subset ?_
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact (show Plan μ ν m from hm).target
  have hc := isCompact_closure_of_isTightMeasureSet (S := S) ht
  rw [closed.closure_eq] at hc
  exact hc

/-- Squared transport cost in the original coordinates. -/
def cost (π : Measure ((E × W) × E)) : ℝ := ∫ z, ‖z.1.1 - z.2‖^2 ∂π

/-- All feasible plans have finite quadratic cost if the two compared
coordinates have finite second moments. -/
theorem Plan.integrable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Plan μ ν π) (hμ : Integrable (fun z => ‖z.1‖^2) μ)
    (hν : Integrable (fun z => ‖z‖^2) ν) :
    Integrable (fun z => ‖z.1.1 - z.2‖^2) π := by
  have hp : MeasurePreserving Prod.fst π μ := ⟨measurable_fst, h.obs⟩
  have hq : MeasurePreserving Prod.snd π ν := ⟨measurable_snd, h.target⟩
  have h1 : MemLp (fun z : (E × W) × E => z.1.1) 2 π :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      (hp.integrable_comp_of_integrable hμ)
  have h2 : MemLp Prod.snd 2 π :=
    (memLp_two_iff_integrable_sq_norm measurable_snd.aestronglyMeasurable).mpr
      (hq.integrable_comp_of_integrable hν)
  exact (memLp_two_iff_integrable_sq_norm (h1.sub h2).aestronglyMeasurable).mp (h1.sub h2)

/-- An optimal plan tested against every other joint law with these marginals. -/
structure Optimal (μ : Measure (E × W)) (ν : Measure E) (π : Measure ((E × W) × E)) : Prop
    extends Plan μ ν π where
  prob : IsProbabilityMeasure π
  finite : Integrable (fun z => ‖z.1.1 - z.2‖^2) π
  minimal : ∀ ρ : Measure ((E × W) × E), IsProbabilityMeasure ρ → Plan μ ν ρ → cost π ≤ cost ρ

theorem exists_optimal (μ : Measure (E × W)) (ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun z => ‖z.1‖^2) μ) (hν : Integrable (fun z => ‖z‖^2) ν) :
    ∃ π, Optimal μ ν π := by
  let S := {m : ProbabilityMeasure ((E × W) × E) | Plan μ ν m}
  have hne : S.Nonempty := ⟨⟨μ.prod ν, inferInstance⟩, independent_plan μ ν⟩
  let F (m : ProbabilityMeasure ((E × W) × E)) :=
    ∫⁻ z : (E × W) × E, ENNReal.ofReal (‖z.1.1 - z.2‖^2) ∂m
  have hl : LowerSemicontinuous F :=
    lower_lintegral (f := fun z : (E × W) × E => (‖z.1.1 - z.2‖^2).toNNReal) (by fun_prop)
  have he (m : ProbabilityMeasure ((E × W) × E)) (hm : Plan μ ν m) :
      ENNReal.ofReal (cost m.toMeasure) = F m :=
    ofReal_integral_eq_lintegral_ofReal (hm.integrable hμ hν)
      (ae_of_all _ fun _ => sq_nonneg _)
  obtain ⟨m, hm, hmin⟩ := (hl.lowerSemicontinuousOn S).exists_isMinOn hne (compact_plans μ ν)
  change Plan μ ν m at hm
  refine ⟨m, hm, inferInstance, hm.integrable hμ hν, ?_⟩
  intro ρ hρ hp
  have hn : 0 ≤ cost ρ := integral_nonneg fun _ => sq_nonneg _
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  exact (he m hm).le.trans ((hmin (a := ⟨ρ, hρ⟩) hp).trans (he ⟨ρ, hρ⟩ hp).ge)

/-- The target variance in the low-coordinate application is `Q + v`. -/
theorem gaussian {n : ℕ} (μ : Measure (Space n × W)) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z => ‖z.1‖^2) μ) (v : ℝ) :
    ∃ π, Optimal μ (normal n v) π :=
  exists_optimal μ _ hμ (normal_energy n v)

section Extension

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

/-- Pull a kernel back to the original experiment. The extension retains
all original random variables, including those outside the observation. -/
theorem lift_kernel {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → A}
    (hx : Measurable x) (κ : Kernel A B) [IsMarkovKernel κ] :
    MeasurePreserving (Prod.map x id) (P ⊗ₘ κ.comap x hx) (P.map x ⊗ₘ κ) := by
  refine ⟨hx.prodMap measurable_id, ?_⟩
  ext s hs
  have ht := (hx.prodMap (measurable_id (α := B))) hs
  rw [Measure.map_apply (hx.prodMap measurable_id) hs, Measure.compProd_apply ht,
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hx]
  rfl

/-- On a standard Borel target the disintegration of any plan can be
sampled from an existing realization of its first marginal. -/
theorem lift_plan [StandardBorelSpace B] [Nonempty B]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → A}
    (hx : Measurable x) (ρ : Measure (A × B)) [IsProbabilityMeasure ρ]
    (hρ : ρ.fst = P.map x) :
    MeasurePreserving (Prod.map x id) (P ⊗ₘ ρ.condKernel.comap x hx) ρ := by
  have h := lift_kernel (P := P) hx ρ.condKernel
  rwa [← hρ, ρ.disintegrate ρ.condKernel] at h

/-- Realization of the minimum by a Markov kernel depending on the
observation `(Z,W)` alone. Its first projection preserves the underlying
experiment and its joint projection attains the optimal cost. -/
theorem gaussian_extension {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Space n × W} (hx : Measurable x)
    (hi : Integrable (fun ω => ‖(x ω).1‖^2) P) (v : ℝ) :
    ∃ κ : Kernel (Space n × W) (Space n), IsMarkovKernel κ ∧
      MeasurePreserving Prod.fst (P ⊗ₘ κ.comap x hx) P ∧
      Optimal (P.map x) (normal n v) ((P ⊗ₘ κ.comap x hx).map (Prod.map x id)) := by
  have hm : Integrable (fun z : Space n × W => ‖z.1‖^2) (P.map x) :=
    (integrable_map_measure (by fun_prop) hx.aemeasurable).mpr hi
  obtain ⟨π, hπ⟩ := gaussian _ hm v
  have := hπ.prob
  refine ⟨π.condKernel, inferInstance, ⟨measurable_fst, Measure.fst_compProd _ _⟩, ?_⟩
  rw [(lift_plan hx π hπ.obs).map_eq]
  exact hπ

variable {C : Type*} [MeasurableSpace C]

/-- Pulling the kernel back to the observation preserves independence of
any previously sampled variable whose law is constant given the observation. -/
theorem lift_independent {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → A}
    (hx : Measurable x) {l : Ω → C} {η : Measure C} [IsProbabilityMeasure η]
    (hl : MeasurePreserving (fun ω => (x ω, l ω)) P ((P.map x).prod η))
    (κ : Kernel A B) [IsMarkovKernel κ] :
    MeasurePreserving (fun z : Ω × B => ((x z.1, z.2), l z.1))
      (P ⊗ₘ κ.comap x hx) (((P ⊗ₘ κ.comap x hx).map (Prod.map x id)).prod η) := by
  rw [(lift_kernel (P := P) hx κ).map_eq]
  have hm : Measurable l := hl.measurable.snd
  have ht : Measurable (fun z : Ω × B => ((x z.1, z.2), l z.1)) := by fun_prop
  refine ⟨ht, ?_⟩
  symm
  apply Measure.prod_eq
  intro s t hs hts
  let f (a : A) := κ a (Prod.mk a ⁻¹' s)
  let g := t.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := Kernel.measurable_kernel_prodMk_left hs
  have hg : Measurable g := measurable_const.indicator hts
  have he : (∫⁻ ω, f (x ω) * g (l ω) ∂P) = (∫⁻ a, f a ∂P.map x) * η t := by
    have hh : Measurable (fun z : A × C => f z.1 * g z.2) := by fun_prop
    calc
      _ = ∫⁻ z, f z.1 * g z.2 ∂(P.map x).prod η := by
        rw [← hl.map_eq, lintegral_map hh hl.measurable]
      _ = _ := by
        rw [lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
        simp [g, lintegral_indicator_const hts]
  rw [Measure.map_apply ht (hs.prod hts), Measure.compProd_apply (ht (hs.prod hts)),
    Measure.compProd_apply hs, ← he]
  apply lintegral_congr
  intro ω
  rw [Kernel.comap_apply]
  by_cases h : l ω ∈ t
  · have hset : Prod.mk ω ⁻¹' (fun z : Ω × B => ((x z.1, z.2), l z.1)) ⁻¹' (s ×ˢ t) =
        Prod.mk (x ω) ⁻¹' s := by ext b; simp [h]
    rw [hset]
    simp [f, g, h]
  · have hset : Prod.mk ω ⁻¹' (fun z : Ω × B => ((x z.1, z.2), l z.1)) ⁻¹' (s ×ˢ t) =
        ∅ := by ext b; simp [h]
    rw [hset]
    simp [g, h]

/-- Starting with the low Gaussian `l` independent of `(Z,W)`, append the
optimizing Gaussian. Then `W` and the two Gaussians have the product law. -/
theorem gaussian_extension_product {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Space n × W} (hx : Measurable x)
    (hi : Integrable (fun ω => ‖(x ω).1‖^2) P) (v : ℝ)
    {l : Ω → C} {η : Measure C} [IsProbabilityMeasure η]
    (hl : MeasurePreserving (fun ω => (x ω, l ω)) P ((P.map x).prod η)) :
    ∃ κ : Kernel (Space n × W) (Space n), IsMarkovKernel κ ∧
      MeasurePreserving Prod.fst (P ⊗ₘ κ.comap x hx) P ∧
      Optimal (P.map x) (normal n v) ((P ⊗ₘ κ.comap x hx).map (Prod.map x id)) ∧
      MeasurePreserving (fun z : Ω × Space n => (((x z.1).2, z.2), l z.1))
        (P ⊗ₘ κ.comap x hx) (((P.map x).snd.prod (normal n v)).prod η) := by
  obtain ⟨κ, hκ, hP, hπ⟩ := gaussian_extension hx hi v
  refine ⟨κ, hκ, hP, hπ, ?_⟩
  let π := (P ⊗ₘ κ.comap x hx).map (Prod.map x id)
  have hm : Measurable (Prod.map (Prod.snd : Space n × W → W) (id : Space n → Space n)) :=
    measurable_snd.prodMap measurable_id
  have hf : MeasurePreserving (Prod.map (Prod.map Prod.snd id) id) (π.prod η)
      (((P.map x).snd.prod (normal n v)).prod η) := by
    refine ⟨hm.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map π η hm measurable_id, Measure.map_id, hπ.independent]
  exact hf.comp (lift_independent hx hl κ)

end Extension

end Six.LowTransport
