import Letters.Channel
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Conditional Gaussian entropy of two independent letters. The inputs and
their labels may have arbitrary distributions. -/

noncomputable section
namespace Letters.Channel
open MeasureTheory ProbabilityTheory Smoothed GaussianList WithLp
open scoped ENNReal ProbabilityTheory

variable {n m : ℕ}

/-- An orthonormal choice of coordinates for the combined letter. -/
def joinIso (n m : ℕ) : WithLp 2 (Space n × Space m) ≃ₗᵢ[ℝ] Space (n+m) :=
  (stdOrthonormalBasis ℝ _).equiv (EuclideanSpace.basisFun _ _) (finCongr (by
    rw [(WithLp.linearEquiv 2 ℝ (Space n × Space m)).finrank_eq, Module.finrank_prod]
    simp [Space]))

def join (x : Space n) (y : Space m) : Space (n+m) := joinIso n m (toLp 2 (x,y))

theorem join_add (x : Space n) (y : Space m) (u : Space n) (v : Space m) :
    join (x+u) (y+v) = join x y + join u v := by
  rw [join, join, join, ← map_add]
  rfl

theorem join_smul (a : ℝ) (x : Space n) (y : Space m) :
    join (a • x) (a • y) = a • join x y := by
  rw [join, join, ← map_smul]
  rfl

theorem norm_join_sq (x : Space n) (y : Space m) :
    ‖join x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [join, (joinIso n m).norm_map, prod_norm_sq_eq_of_L2]
  rfl

theorem measurable_join {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Space n} {Y : Ω → Space m}
    (hX : Measurable X) (hY : Measurable Y) : Measurable (fun ω => join (X ω) (Y ω)) :=
  (joinIso n m).continuous.measurable.comp
    ((MeasurableEquiv.toLp 2 (Space n × Space m)).measurable.comp (hX.prodMk hY))

private theorem pdf_join (x : Space n) (y : Space m) :
    pdf 1 (join x y) = pdf 1 x * pdf 1 y := by
  have hd : Module.finrank ℝ (Space (n+m)) =
      Module.finrank ℝ (Space n) + Module.finrank ℝ (Space m) := by simp [Space]
  rw [GaussianList.pdf, GaussianList.pdf, GaussianList.pdf, norm_join_sq, mass, mass, mass,
    hd, Nat.cast_add, add_div, Real.rpow_add (by positivity : 0 < 2 * Real.pi * 1),
    neg_add, add_div, Real.exp_add, div_mul_div_comm]

section Independent

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → Space n} {Y : Θ → Space m}

private theorem density_join (μ : Measure Ω) (ν : Measure Θ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (X : Ω → Space n) (Y : Θ → Space m) (x : Space n) (y : Space m) :
    density (μ.prod ν) (fun w => join (X w.1) (Y w.2)) (join x y) =
      density μ X x * density ν Y y := by
  have he (u : Space n) (v : Space m) : join x y - join u v = join (x-u) (y-v) := by
    rw [join, join, join, ← map_sub]
    rfl
  unfold density
  simp_rw [he, pdf_join]
  exact integral_prod_mul (μ := μ) (ν := ν) (fun u => pdf 1 (x - X u))
    (fun v => pdf 1 (y - Y v))

private theorem density_normalized (hX : Measurable X) :
    (∫ x, density μ X x) = 1 := by
  have ho : Measurable (fun p : Ω × Space n => X p.1 + p.2) :=
    (hX.comp measurable_fst).add measurable_snd
  have h : (∫ _ : Ω × Space n, (1 : ℝ) ∂μ.prod (stdGaussian (Space n))) = 1 := by simp
  rw [← integral_map ho.aemeasurable (show Measurable (fun _ : Space n => (1 : ℝ))
      from measurable_const).aestronglyMeasurable,
    observation_law hX, integral_withDensity_eq_integral_toReal_smul
      (measurable_density hX).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (density_pos hX _).le, mul_one] using h

/-- Gaussian smoothing commutes with the orthogonal combination of two
independent letters. The entropy is in ordinary nats before normalization. -/
theorem entropy_prod (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (hj : Integrable (fun ω => ‖Y ω‖ ^ 2) ν) :
    entropy (μ.prod ν) (fun w => join (X w.1) (Y w.2)) = entropy μ X + entropy ν Y := by
  let e := (MeasurableEquiv.toLp 2 (Space n × Space m)).trans (joinIso n m).toMeasurableEquiv
  have he : MeasurePreserving e :=
    (joinIso n m).measurePreserving.comp (volume_preserving_toLp (Space n) (Space m))
  let d := density (μ.prod ν) (fun w => join (X w.1) (Y w.2))
  let a := density μ X
  let b := density ν Y
  let f := fun x => a x * -Real.log (a x)
  let g := fun y => b y * -Real.log (b y)
  have ha : (∫ x, a x) = 1 := density_normalized hX
  have hb : (∫ y, b y) = 1 := density_normalized hY
  have hf : Integrable f := integrable_entropy hX hi
  have hg : Integrable g := integrable_entropy hY hj
  have hfg (z : Space n × Space m) :
      d (e z) * -Real.log (d (e z)) = f z.1 * b z.2 + a z.1 * g z.2 := by
    change d (join z.1 z.2) * -Real.log (d (join z.1 z.2)) = _
    dsimp only [d, f, g, a, b]
    rw [density_join, Real.log_mul (density_pos hX _).ne' (density_pos hY _).ne']
    ring
  change (∫ u, d u * -Real.log (d u)) = (∫ x, f x) + ∫ y, g y
  rw [← he.integral_comp' (fun u => d u * -Real.log (d u))]
  change (∫ z, d (e z) * -Real.log (d (e z)) ∂volume.prod volume) = _
  simp_rw [hfg]
  rw [integral_add (hf.mul_prod (integrable_of_integral_eq_one hb))
      ((integrable_of_integral_eq_one ha).mul_prod hg),
    integral_prod_mul f b, integral_prod_mul a g, ha, hb, one_mul, mul_one]

end Independent

section Kernels

variable {U V E F : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace E] [MeasurableSpace F]

private def groupLabels (p : (U × E) × (V × F)) : (U × V) × (E × F) :=
  ((p.1.1, p.2.1), (p.1.2, p.2.2))

private theorem measurable_groupLabels :
    Measurable (groupLabels (U := U) (V := V) (E := E) (F := F)) := by
  unfold groupLabels
  fun_prop

/-- Two independent draws from joint laws can be generated by first
drawing the two labels, then drawing the two signals in parallel. -/
private theorem parallel_joint (ρ : Measure U) (τ : Measure V)
    [IsFiniteMeasure ρ] [IsFiniteMeasure τ]
    (K : Kernel U E) (L : Kernel V F) [IsMarkovKernel K] [IsMarkovKernel L] :
    ((ρ ⊗ₘ K).prod (τ ⊗ₘ L)).map groupLabels = ρ.prod τ ⊗ₘ (K ∥ₖ L) := by
  ext s hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  let f := s.indicator (1 : (U × V) × (E × F) → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator hs
  let g : (U × E) × (V × F) → ℝ≥0∞ := f ∘ groupLabels
  have hg : Measurable g := hf.comp measurable_groupLabels
  rw [lintegral_map hf measurable_groupLabels, Measure.lintegral_compProd hf]
  change (∫⁻ z, g z ∂(ρ ⊗ₘ K).prod (τ ⊗ₘ L)) = _
  rw [lintegral_prod _ hg.aemeasurable, Measure.lintegral_compProd
      (hg.lintegral_prod_right' (ν := τ ⊗ₘ L)),
    lintegral_prod _ (hf.lintegral_kernel_prod_right' (κ := K ∥ₖ L)).aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun u => ?_)
  have h (x : E) :
      (∫⁻ z, g ((u,x),z) ∂τ ⊗ₘ L) =
      ∫⁻ v, ∫⁻ y, f ((u,v),(x,y)) ∂L v ∂τ :=
    Measure.lintegral_compProd (hg.comp measurable_prodMk_left)
  have h' (v : V) :
      (∫⁻ z, f ((u,v),z) ∂(K ∥ₖ L) (u,v)) =
      ∫⁻ x, ∫⁻ y, f ((u,v),(x,y)) ∂L v ∂K u :=
    Kernel.lintegral_parallelComp (u,v) (hf.comp measurable_prodMk_left)
  simp_rw [h, h']
  have hm : Measurable (fun p : (E × V) × F => f ((u,p.1.2),(p.1.1,p.2))) :=
    hf.comp ((measurable_const.prodMk measurable_fst.snd).prodMk
      (measurable_fst.fst.prodMk measurable_snd))
  exact lintegral_lintegral_swap
    (hm.lintegral_kernel_prod_right' (κ := L.prodMkLeft E)).aemeasurable

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {A : Ω → U} {B : Θ → V}
    [StandardBorelSpace E] [StandardBorelSpace F] [Nonempty E] [Nonempty F]
    {X : Ω → E} {Y : Θ → F}

/-- The separate regular conditional distributions suffice on a product
law, with no regularity assumption on the original sample spaces. -/
theorem conditional_prod (μ : Measure Ω) (ν : Measure Θ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hA : Measurable A) (hB : Measurable B) (hX : Measurable X) (hY : Measurable Y) :
    condDistrib (Prod.map X Y) (Prod.map A B) (μ.prod ν) =ᵐ[(μ.map A).prod (ν.map B)]
      (condDistrib X A μ ∥ₖ condDistrib Y B ν) := by
  rw [Measure.map_prod_map _ _ hA hB]
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hA.prodMap hB) (hX.prodMap hY) ?_
  rw [← Measure.map_prod_map _ _ hA hB, ← parallel_joint,
    compProd_map_condDistrib hA.aemeasurable hX.aemeasurable,
    compProd_map_condDistrib hB.aemeasurable hY.aemeasurable,
    Measure.map_prod_map _ _ (hA.prodMk hX) (hB.prodMk hY),
    Measure.map_map measurable_groupLabels ((hA.prodMk hX).prodMap (hB.prodMk hY))]
  rfl

end Kernels

section ConditionalProduct

variable {Ω Θ U V : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace U] [MeasurableSpace V]
    {A : Ω → U} {B : Θ → V} {X : Ω → Space n} {Y : Θ → Space m}

private theorem energy_disintegrated {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : Measurable A) (hX : Measurable X) (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    Integrable (fun x => ‖id x‖ ^ 2) (condDistrib X A μ ∘ₘ μ.map A) := by
  rw [condDistrib_comp_map hA.aemeasurable hX.aemeasurable]
  exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr hi

private theorem entropy_parallel (ρ : Measure U) (τ : Measure V)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]
    (K : Kernel U (Space n)) (L : Kernel V (Space m)) [IsMarkovKernel K] [IsMarkovKernel L]
    (hx : Integrable (fun x => ‖id x‖ ^ 2) (K ∘ₘ ρ))
    (hy : Integrable (fun y => ‖id y‖ ^ 2) (L ∘ₘ τ)) :
    conditional (ρ.prod τ) (K ∥ₖ L) (fun z => join z.1 z.2) =
      conditional ρ K id + conditional τ L id := by
  have hx' := conditional_integrable (ν := ρ) (K := K) (X := id) measurable_id hx
  have hy' := conditional_integrable (ν := τ) (K := L) (X := id) measurable_id hy
  have ha := (measurePreserving_fst (μ := ρ) (ν := τ)).quasiMeasurePreserving.ae
    (Measure.ae_integrable_of_integrable_comp hx)
  have hb := (measurePreserving_snd (μ := ρ) (ν := τ)).quasiMeasurePreserving.ae
    (Measure.ae_integrable_of_integrable_comp hy)
  unfold conditional
  calc
    _ = ∫ z, entropy (K z.1) id + entropy (L z.2) id ∂ρ.prod τ := by
      apply integral_congr_ae
      filter_upwards [ha, hb] with z h₁ h₂
      rw [Kernel.parallelComp_apply]
      exact entropy_prod (μ := K z.1) (ν := L z.2)
        (X := id) (Y := id) measurable_id measurable_id h₁ h₂
    _ = _ := by
      rw [integral_add (hx'.comp_fst τ) (hy'.comp_snd ρ),
        integral_fun_fst (fun a => entropy (K a) id),
        integral_fun_snd (fun b => entropy (L b) id), probReal_univ, probReal_univ,
        one_smul, one_smul]

/-- Additivity for independent letters, each with its own label. -/
theorem entropyGiven_prod (μ : Measure Ω) (ν : Measure Θ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hA : Measurable A) (hB : Measurable B) (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (hj : Integrable (fun ω => ‖Y ω‖ ^ 2) ν) :
    entropyGiven (μ.prod ν) (Prod.map A B) (fun w => join (X w.1) (Y w.2)) =
      entropyGiven μ A X + entropyGiven ν B Y := by
  let : IsProbabilityMeasure (μ.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (ν.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  let f := fun z : Space n × Space m => join z.1 z.2
  have hf : Measurable f := measurable_join measurable_fst measurable_snd
  change entropyGiven (μ.prod ν) (Prod.map A B) (f ∘ Prod.map X Y) = _
  rw [entropyGiven_comp (hA.prodMap hB) (hX.prodMap hY) hf, ← Measure.map_prod_map _ _ hA hB]
  refine Eq.trans ?_ (entropy_parallel (μ.map A) (ν.map B)
    (condDistrib X A μ) (condDistrib Y B ν) (energy_disintegrated hA hX hi)
      (energy_disintegrated hB hY hj))
  apply integral_congr_ae
  filter_upwards [conditional_prod μ ν hA hB hX hY] with z hz
  rw [hz]

end ConditionalProduct

end Letters.Channel
