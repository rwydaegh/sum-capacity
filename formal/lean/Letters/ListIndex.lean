import Letters.ListObservation
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Keep the index along with the list and the noisy vector. The chain
rule separates the information in the list from the information about
the chosen index. Additional side observations can only increase the latter. -/
noncomputable section

namespace Letters.ListIndex
open MeasureTheory ProbabilityTheory InformationTheory GaussianList
open scoped ENNReal

variable {ι Y W : Type*} [MeasurableSpace ι] [MeasurableSpace Y] [MeasurableSpace W]

def info (μ : Measure (Y × ι)) (u : Measure ι) := klDiv μ (μ.fst.prod u)

theorem chain [StandardBorelSpace ι] [Nonempty ι]
    (μ : Measure (Y × ι)) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (u : Measure ι) [IsProbabilityMeasure u] :
    klDiv μ (ν.prod u) = klDiv μ.fst ν + info μ u := by
  have h := klDiv_compProd_eq_add μ.fst ν μ.condKernel (Kernel.const Y u)
  rw [μ.disintegrate μ.condKernel,Measure.compProd_const,Measure.compProd_const] at h
  exact h

theorem forget (μ : Measure (W × ι)) [IsProbabilityMeasure μ]
    (u : Measure ι) [IsProbabilityMeasure u] {f : W → Y} (hf : Measurable f) :
    info (μ.map (Prod.map f id)) u ≤ info μ u := by
  have hm : Measurable (Prod.map f (id : ι → ι)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  have he : (μ.map (Prod.map f id)).fst = μ.fst.map f := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst hm,
      Measure.map_map hf measurable_fst]
    rfl
  unfold info
  have hh := Measure.map_prod_map μ.fst u hf measurable_id
  rw [Measure.map_id] at hh
  rw [he, hh]
  exact klDiv_map_le μ (μ.fst.prod u) hm

abbrev Source (ι E : Type*) := (ι → E) × ι × E
abbrev Data (ι E : Type*) := ((ι → E) × E) × ι

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def keep (l : ℝ) (z : Source ι E) : Data ι E := (observe l z,z.2.1)
def density (l : ℝ) (z : Data ι E) := ratio l (z.1.1 z.2) z.1.2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [MeasurableSingletonClass ι]

theorem measurable_keep (l : ℝ) : Measurable (keep (ι := ι) (E := E) l) :=
  (measurable_observe l).prodMk measurable_snd.fst

theorem measurable_density (l : ℝ) : Measurable (density (ι := ι) (E := E) l) := by
  apply measurable_from_prod_countable_left
  intro i
  have hv : Measurable (fun z : (ι → E) × E => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hs : Measurable (fun z : (ι → E) × E => z.2 - l • z.1 i) :=
    measurable_snd.sub (hv.const_smul l)
  have hn := (continuous_pdf (E := E) 1).measurable.comp hs
  have hd : Measurable (fun z : (ι → E) × E => GaussianList.pdf (1+l^2) z.2) :=
    (continuous_pdf (E := E) (1+l^2)).measurable.comp measurable_snd
  exact hn.div hd

variable (ι E)

def source : Measure (Source ι E) :=
  (Measure.pi (fun _ : ι => stdGaussian E)).prod ((Fano.uniform ι).prod (stdGaussian E))

def base (l : ℝ) : Measure ((ι → E) × E) :=
  (Measure.pi (fun _ : ι => stdGaussian E)).prod (gaussian E (1+l^2))

def full (l : ℝ) : Measure (Data ι E) := (source ι E).map (keep l)

variable {ι E} [Nonempty ι]

instance source_prob : IsProbabilityMeasure (source ι E) := by
  unfold source
  infer_instance

instance full_prob (l : ℝ) : IsProbabilityMeasure (full ι E l) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_keep l).aemeasurable).2 inferInstance

omit [Nonempty ι] [MeasurableSingletonClass ι] in
instance base_prob (l : ℝ) : IsProbabilityMeasure (base ι E l) := by
  let : IsProbabilityMeasure (gaussian E (1+l^2)) := gaussian_probability (by positivity)
  unfold base
  infer_instance

omit [Nonempty ι] in
theorem marginal (l : ℝ) (k : ι) : (full ι E l).fst = (iid E l k).joint := by
  rw [full,Measure.fst,Measure.map_map measurable_fst (measurable_keep l)]
  exact iid_observation l k

omit [Nonempty ι] in
theorem uniform_index (l : ℝ) :
    (full ι E l).snd = Fano.uniform ι := by
  rw [full,Measure.snd,Measure.map_map measurable_snd (measurable_keep l)]
  exact (measurePreserving_fst.comp measurePreserving_snd).map_eq

omit [Nonempty ι] in
theorem density_eq (l : ℝ) :
    full ι E l = Empirical.output ((base ι E l).prod (Fano.uniform ι)) (density l) := by
  let : IsProbabilityMeasure (gaussian E (1+l^2)) := gaussian_probability (by positivity)
  ext s hs
  let f := s.indicator (1 : Data ι E → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator hs
  let h := fun z : Data ι E => ENNReal.ofReal (density l z) * f z
  have hh : Measurable h := (measurable_density l).ennreal_ofReal.mul hf
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, full,
    lintegral_map hf (measurable_keep l), Empirical.output,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_density l).ennreal_ofReal hf]
  change (∫⁻ z, f (keep l z) ∂source ι E) =
    ∫⁻ z, h z ∂(base ι E l).prod (Fano.uniform ι)
  have hfk : Measurable (fun z => f (keep l z)) := hf.comp (measurable_keep l)
  rw [source,base,lintegral_prod _ hfk.aemeasurable,
    lintegral_prod _ hh.aemeasurable,lintegral_prod _ hh.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun v => ?_
  have h₁ : Measurable (fun z : ι × E => f (keep l (v,z))) :=
    (hf.comp (measurable_keep l)).comp measurable_prodMk_left
  have h₂ : Measurable (fun z : E × ι => h ((v,z.1),z.2)) :=
    hh.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_prod _ h₁.aemeasurable]
  have hw := (lintegral_prod (μ := gaussian E (1+l^2)) (ν := Fano.uniform ι) _
    h₂.aemeasurable).symm.trans (lintegral_prod_symm _ h₂.aemeasurable)
  refine Eq.trans ?_ hw.symm
  refine lintegral_congr fun j => ?_
  have hu := GaussianList.translate l (v j) (f := fun y => f ((v,y),j))
    (hf.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  rw [gaussian_one] at hu
  exact hu

set_option maxHeartbeats 600000 in
theorem decompose (l : ℝ) (k : ι) :
    klDiv (full ι E l) ((base ι E l).prod (Fano.uniform ι)) =
      (iid E l k).information + info (full ι E l) (Fano.uniform ι) := by
  let : IsProbabilityMeasure (gaussian E 1) := gaussian_probability one_pos
  let : IsProbabilityMeasure (gaussian E (1+l^2)) := gaussian_probability (by positivity)
  refine (chain (full ι E l) (base ι E l) (Fano.uniform ι)).trans ?_
  have hb : (iid E l k).joint.fst.prod (iid E l k).joint.snd = base ι E l := by
    rw [Empirical.Ensemble.joint_fst,Empirical.Ensemble.joint_snd]
    unfold base
    rw [gaussian_one E]
  rw [marginal l k, Empirical.Ensemble.information, hb]

end Letters.ListIndex
