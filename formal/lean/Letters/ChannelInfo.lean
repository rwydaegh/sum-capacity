import Letters.ChannelResidual
import Letters.LabelBalance
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Conditional mutual information of a noisy vector. The actual joint law
keeps the decoded data and the observation. The reference law draws the
observation from its conditional distribution given only the old data.
The old data are a measurable function of the decoded data. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory InformationTheory Smoothed
open scoped ENNReal ProbabilityTheory

variable {Ω U V : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- KL definition of the information gained by going from f(D) to D.
The two distributions have the same decoded-data marginal and the same
joint distribution of the old data and the observation. -/
def information (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → U) (Y : Ω → E)
    {f : U → V} (hf : Measurable f) : ℝ≥0∞ :=
  klDiv (μ.map (fun ω => (D ω, Y ω)))
    (μ.map D ⊗ₘ (condDistrib Y (f ∘ D) μ).comap f hf)

section Comparison

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → U} {X : Ω → E} {f : U → V}

private theorem from_fibers (ν : Measure U) [IsFiniteMeasure ν] (K : Kernel U E)
    [IsMarkovKernel K] {p : U × E → ℝ} (hp : Measurable p)
    (he : ∀ᵐ d ∂ν, K d = volume.withDensity (fun y => ENNReal.ofReal (p (d, y)))) :
    ν ⊗ₘ K = (ν.prod volume).withDensity (fun w => ENNReal.ofReal (p w)) := by
  ext s hs
  rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hp.ennreal_ofReal.indicator hs).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [he] with d hd
  rw [hd, withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

private theorem predictive_law {L : Ω → V} (hL : Measurable L) (hX : Measurable X) :
    ∀ᵐ w ∂μ.map L, condDistrib (fun z : Ω × E => X z.1 + z.2)
      (L ∘ Prod.fst) (μ.prod (stdGaussian E)) w =
      volume.withDensity (fun y =>
        ENNReal.ofReal (density (condDistrib X L μ w) id y)) := by
  have he : (μ.prod (stdGaussian E)).map Prod.snd = stdGaussian E := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hi : IndepFun (fun w : Ω × E => (L w.1, X w.1)) Prod.snd
      (μ.prod (stdGaussian E)) := indepFun_prod (hL.prodMk hX) measurable_id
  have h := conditional_law (hL.comp measurable_fst) (hX.comp measurable_fst)
    measurable_snd he hi
  rw [← Measure.map_map hL measurable_fst, Measure.map_fst_prod, measure_univ, one_smul] at h
  filter_upwards [h, condDistrib_fst_prod (μ := μ) hL.aemeasurable hX.aemeasurable
    (stdGaussian E)] with w hw hw'
  rw [← hw']
  exact hw

/-- Density of the conditional-product law. It uses the old label f(D)
to predict the observation even though D is retained in the joint space. -/
theorem reference_law (hD : Measurable D) (hX : Measurable X) (hf : Measurable f) :
    μ.map D ⊗ₘ (condDistrib (fun z : Ω × E => X z.1 + z.2)
        ((f ∘ D) ∘ Prod.fst) (μ.prod (stdGaussian E))).comap f hf =
      ((μ.map D).prod volume).withDensity (fun z : U × E =>
        ENNReal.ofReal (density (condDistrib X (f ∘ D) μ (f z.1)) id z.2)) := by
  have hp' : Measurable (fun z : U × E => density (condDistrib X (f ∘ D) μ (f z.1)) id z.2) :=
    by simpa only [Kernel.comap_apply] using
      measurable_fiber ((condDistrib X (f ∘ D) μ).comap f hf)
  refine from_fibers (μ.map D) _ hp' ?_
  have h := predictive_law (μ := μ) (hf.comp hD) hX
  rw [← Measure.map_map hf hD] at h
  exact ae_of_ae_map (p := fun v => condDistrib (fun z : Ω × E => X z.1 + z.2)
    ((f ∘ D) ∘ Prod.fst) (μ.prod (stdGaussian E)) v =
    volume.withDensity (fun y => ENNReal.ofReal (density (condDistrib X (f ∘ D) μ v) id y)))
    hf.aemeasurable h

/-- Information in a refinement of a label. Both the KL divergence and the
two conditional entropies are finite for every signal of finite energy. -/
theorem information_eq (hD : Measurable D) (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (hf : Measurable f) :
    let I := information (μ.prod (stdGaussian E)) (D ∘ Prod.fst)
      (fun z => X z.1 + z.2) hf
    I ≠ ∞ ∧ I.toReal = entropyGiven μ (f ∘ D) X - entropyGiven μ D X := by
  let J := (μ.prod (stdGaussian E)).map (fun p => (D p.1, X p.1 + p.2))
  let R := μ.map D ⊗ₘ (condDistrib (fun z : Ω × E => X z.1 + z.2)
    ((f ∘ D) ∘ Prod.fst) (μ.prod (stdGaussian E))).comap f hf
  let F : U × E → V × E := Prod.map f id
  let K := condDistrib X (f ∘ D) μ
  have hm : Measurable (fun p : Ω × E => (D p.1, X p.1 + p.2)) :=
    (hD.comp measurable_fst).prodMk ((hX.comp measurable_fst).add measurable_snd)
  have hF : Measurable F := hf.prodMap measurable_id
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hmap : J.map F =
      (μ.prod (stdGaussian E)).map (fun p => ((f ∘ D) p.1, X p.1 + p.2)) :=
    Measure.map_map hF hm
  have hlog : Integrable (fun z : V × E => -Real.log (density (K z.1) id z.2))
      (J.map F) := by
    rw [hmap]
    exact labelled_loss_integrable (hf.comp hD) hX hi
  have hg : Measurable (fun z : U × E => density (K (f z.1)) id z.2) := by
    simpa only [Kernel.comap_apply] using measurable_fiber (K.comap f hf)
  have he : klDiv J R ≠ ∞ ∧ (klDiv J R).toReal =
      (∫ z, -Real.log (density (K (f z.1)) id z.2) ∂J) -
        ∫ z, -Real.log (density (condDistrib X D μ z.1) id z.2) ∂J :=
    kl_of_densities (measurable_fiber (condDistrib X D μ)) hg
      (fun _ => density_pos measurable_id _) (fun _ => density_pos measurable_id _)
      (labelled_observation_law hD hX) (reference_law hD hX hf)
      (labelled_loss_integrable hD hX hi) (hlog.comp_measurable hF)
  have hD' : (μ.prod (stdGaussian E)).map (D ∘ Prod.fst) = μ.map D := by
    rw [← Measure.map_map hD measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  dsimp only [information]
  rw [hD']
  refine ⟨he.1, he.2.trans ?_⟩
  rw [entropyGiven_eq_labelled_loss (hf.comp hD) hX hi, entropyGiven_eq_labelled_loss hD hX hi,
    ← hmap]
  exact congrArg (· - (∫ z, -Real.log (density (condDistrib X D μ z.1) id z.2) ∂J))
    (integral_map hF.aemeasurable (measurable_fiber K).log.neg.aestronglyMeasurable).symm

/-- Revealing further data cannot increase conditional output entropy. -/
theorem entropyGiven_refinement (hD : Measurable D) (hX : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ) (hf : Measurable f) :
    entropyGiven μ D X ≤ entropyGiven μ (f ∘ D) X := by
  rw [← sub_nonneg, ← (information_eq hD hX hi hf).2]
  exact ENNReal.toReal_nonneg

end Comparison


section Rows

variable {n : ℕ}

/-- The KL information in each of the four decoding steps. The first
component of the decoded data contains X and also its own label if that
label was already known. The second component is the other label. -/
def rowInformation (a : ℝ) (x y : Input n) (u v : Bool) : ℝ≥0∞ :=
  let μ := (x.μ.prod y.μ).prod (stdGaussian (Space n))
  let Y := observation a x y
  let D := Prod.map (fun t => (x.X t, x.label t)) y.label
  let D' := Prod.map x.X y.label
  match u, v with
  | true, true => information μ (D ∘ Prod.fst) Y
      (measurable_fst.snd.prodMk measurable_snd)
  | false, true => information μ (D' ∘ Prod.fst) Y measurable_snd
  | true, false => information μ (D ∘ Prod.fst) Y measurable_fst.snd
  | false, false => information μ (D' ∘ Prod.fst) Y (measurable_const (a := ()))

theorem signal_energy (a : ℝ) (x y : Input n) :
    Integrable (fun w => ‖x.X w.1 + a • y.X w.2‖ ^ 2) (x.μ.prod y.μ) := by
  have hx : Measurable (fun w : x.Ω × y.Ω => x.X w.1) := x.measurable_X.comp measurable_fst
  have hy : Measurable (fun w : x.Ω × y.Ω => y.X w.2) := y.measurable_X.comp measurable_snd
  have hu := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mpr (x.energy.comp_fst y.μ)
  have hv := (memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mpr (y.energy.comp_snd x.μ)
  exact (memLp_two_iff_integrable_sq_norm (hx.add (hy.const_smul a)).aestronglyMeasurable).mp
    (hu.add (hv.const_smul a))

private theorem information_decoded (a : ℝ) (x y : Input n)
    {W : Type} [MeasurableSpace W] {A : x.Ω → W} (hA : Measurable A)
    {g : W → Space n} (hg : Measurable g) (hx : x.X = g ∘ A) {f : W × y.W → V} (hf : Measurable f) :
    let D := Prod.map A y.label
    let I := information ((x.μ.prod y.μ).prod (stdGaussian (Space n)))
      (D ∘ Prod.fst) (observation a x y) hf
    I ≠ ∞ ∧ I.toReal = entropyGiven (x.μ.prod y.μ) (f ∘ D)
      (fun w => x.X w.1 + a • y.X w.2) - residual a x y := by
  have hm : Measurable (fun w : x.Ω × y.Ω => x.X w.1 + a • y.X w.2) :=
    (x.measurable_X.comp measurable_fst).add ((y.measurable_X.comp measurable_snd).const_smul a)
  have h := information_eq (hA.prodMap y.measurable_label) hm (signal_energy a x y) hf
  exact ⟨h.1, h.2.trans (congrArg (_ - ·) (after_decoding a x y hA hg hx))⟩

/-- All four mutual informations are finite, and the same residual
entropy works for every decoding set. -/
theorem rowInformation_eq (a : ℝ) (x y : Input n) (u v : Bool) :
    rowInformation a x y u v ≠ ∞ ∧ (rowInformation a x y u v).toReal =
      output a x y u v - residual a x y := by
  have hm := x.measurable_X.prodMk x.measurable_label
  cases u <;> cases v
  · exact information_decoded a x y x.measurable_X measurable_id rfl (measurable_const (a := ()))
  · exact information_decoded a x y x.measurable_X measurable_id rfl measurable_snd
  · exact information_decoded a x y hm measurable_fst rfl measurable_fst.snd
  · exact information_decoded a x y hm measurable_fst rfl (measurable_fst.snd.prodMk measurable_snd)

theorem row_eq_information (a : ℝ) (x y : Input n) (u v : Bool) :
    row a x y u v = 2 / (n : ℝ) * (rowInformation a x y u v).toReal := by
  rw [(rowInformation_eq a x y u v).2]
  rfl

theorem row_nonneg (a : ℝ) (x y : Input n) (u v : Bool) :
    0 ≤ row a x y u v := by
  rw [row_eq_information]
  exact mul_nonneg (by positivity) ENNReal.toReal_nonneg

end Rows


section Independent

/-- An invertible rearrangement of the observation preserves information. -/
theorem kl_rearrange (ρ τ : Measure U) [IsFiniteMeasure ρ] [IsFiniteMeasure τ]
    (e : U ≃ᵐ V) : klDiv ρ τ = klDiv (ρ.map e) (τ.map e) := by
  refine le_antisymm ?_ (klDiv_map_le ρ τ e.measurable)
  have h := klDiv_map_le (ρ.map e) (τ.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- If the decoded index is independent of the old side information, its
conditional information is its ordinary mutual information with the pair
of side information and observation. No finiteness of the alphabet is needed. -/
theorem information_index (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Ω → V} {J : Ω → U} {Y : Ω → E} {u : Measure U} [IsProbabilityMeasure u]
    (hS : Measurable S) (hJ : Measurable J) (hY : Measurable Y)
    (he : μ.map (fun ω => (J ω, S ω)) = u.prod (μ.map S)) :
    information μ (fun ω => (J ω, S ω)) Y measurable_snd =
      klDiv (μ.map (fun ω => (J ω, S ω, Y ω))) (u.prod (μ.map (fun ω => (S ω, Y ω)))) := by
  let K := condDistrib Y S μ
  have hc : Kernel.const U (μ.map S) ⊗ₖ K.prodMkLeft U =
      Kernel.const U (μ.map S ⊗ₘ K) := by
    ext a s hs
    rw [Kernel.compProd_apply hs, Kernel.const_apply, Kernel.const_apply,
      Measure.compProd_apply hs]
    rfl
  have hr : (u.prod (μ.map S) ⊗ₘ K.prodMkLeft U).map MeasurableEquiv.prodAssoc =
      u.prod (μ.map (fun ω => (S ω, Y ω))) := by
    rw [← Measure.compProd_const, Measure.compProd_assoc', hc, Measure.compProd_const,
      ← compProd_map_condDistrib hS.aemeasurable hY.aemeasurable]
  unfold information
  rw [he]
  change klDiv (μ.map (fun ω => ((J ω, S ω), Y ω))) (u.prod (μ.map S) ⊗ₘ K.prodMkLeft U) = _
  rw [kl_rearrange _ _ MeasurableEquiv.prodAssoc, hr, Measure.map_map
    MeasurableEquiv.prodAssoc.measurable ((hJ.prodMk hS).prodMk hY)]
  rfl

end Independent

end Letters.Channel
