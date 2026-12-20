import Six.RealStopVolume
import Six.RealStopNormalize
import Six.SyncJoinDecouple

/-! A diagonal Gaussian convolution has a positive density with an
integrable log. Restoring the physical units of the active marginal
gives its entropy in the convention of the synchronized comparison. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Channel GaussianInputs Real
open scoped ENNReal

variable {κ E Ω : Type} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E} (e : OrthonormalBasis κ ℝ E) (S : κ → ℝ)

def FiniteEntropy (J : Measure E) : Prop :=
  ∃ g : E → ℝ, Measurable g ∧ (∀ z, 0 < g z) ∧
    J = volume.withDensity (fun z => ENNReal.ofReal (g z)) ∧
    Integrable (fun z => -log (g z)) J

theorem finite_reading (hs : ∀ i, 0 < S i) (hx : Measurable X) (hi : MemLp X 2 μ) :
    FiniteEntropy (readingLaw e S μ X) := by
  let U := inverseRoot e S ∘ X
  have hu : Measurable U := (inverseRoot e S).continuous.measurable.comp hx
  have hu' : MemLp U 2 μ := hi.continuousLinearMap_comp _
  let Y := fun w : Ω × E => U w.1 + w.2
  have hy : Measurable Y := (hu.comp measurable_fst).add measurable_snd
  let g := Smoothed.density μ U
  have hd : Measurable g := Smoothed.measurable_density hu
  have hp : ∀ y, 0 < g y := Smoothed.density_pos hu
  have hz : HasLaw Y (volume.withDensity (fun z => ENNReal.ofReal (g z)))
      (μ.prod (stdGaussian E)) := ⟨hy.aemeasurable, Smoothed.observation_law hu⟩
  have hj : Integrable (fun w => -log (g (Y w))) (μ.prod (stdGaussian E)) := by
    refine hz.integrable_comp (f := fun z => -log (g z)) ?_
    rw [integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hp _).le] using
      Smoothed.integrable_entropy hu hu'.norm.integrable_sq
  have he : (fun w : Ω × E => X w.1 + rootMap e S w.2) = rootMap e S ∘ Y := by
    funext w
    simp only [Function.comp_apply, Y, U, map_add, rootMap_inv e S hs]
  have hm : Measurable (volumePdf e S g) :=
    measurable_const.mul (hd.comp (inverseRoot e S).continuous.measurable)
  have ho : HasLaw (rootMap e S ∘ Y)
      (volume.withDensity (fun z => ENNReal.ofReal (volumePdf e S g z)))
      (μ.prod (stdGaussian E)) :=
    HasLaw.comp ⟨(rootMap e S).continuous.aemeasurable, map_volume_density e S hs hd⟩ hz
  rw [readingLaw, he]
  refine ⟨_,hm,fun _ => mul_pos (inv_pos.mpr (jacobian_pos S hs)) (hp _),ho.map_eq,?_⟩
  rw [integrable_map_measure (g := fun z => -log (volumePdf e S g z))
    hm.log.neg.aestronglyMeasurable ho.aemeasurable]
  exact (entropy e S hs (Y := fun w => ((), Y w)) (g := g ∘ Prod.snd)
    (ae_of_all _ fun w => hp (Y w)) hj).1

theorem flow_law (hs : ∀ i, 0 < S i) (hx : Measurable X) (hi : MemLp X 2 μ) :
    RealFlow.H e μ X S = physicalEntropy (readingLaw e S μ X) -
      Module.finrank ℝ E * log (2 * π) := by
  rw [flow_normalize e S hx hi, entropy_reading e S hs hx hi]

variable {r : ℕ} {Y : Ω → Space r} {t : ℝ}

theorem marginal_entropy (hy : Measurable Y) (hi : MemLp Y 2 μ) (ht : 0 < t) :
    let V := (μ.prod (normal r t)).map (SyncJoin.side Y)
    FiniteEntropy V ∧ SyncJoin.H μ (SyncJoin.units (fun _ => t) Y) +
      (∑ _ : Fin r, log t) = physicalEntropy V - r * (1 + log (2 * π)) := by
  let a := SyncJoin.axes r
  let B : Fin r → ℝ := fun _ => t
  have hm : Measurable (fun z : Space r => √t • z) := by fun_prop
  have he : (μ.prod (normal r t)).map (SyncJoin.side Y) = readingLaw a B μ Y := by
    have h := Measure.map_prod_map μ (stdGaussian (Space r)) measurable_id hm
    rw [Measure.map_id] at h
    rw [normal,h,Measure.map_map (SyncJoin.side_meas hy) (measurable_id.prodMap hm),readingLaw]
    congr 1
    funext z
    change Y z.1 + √t • z.2 = Y z.1 + rootMap a B z.2
    exact congrArg (Y z.1 + ·) (FineRotation.diag_const a (√t) z.2).symm
  dsimp only
  rw [he]
  refine ⟨finite_reading a B (fun _ => ht) hy hi,?_⟩
  rw [entropy_reading a B (fun _ => ht) hy hi,SyncJoin.H]
  unfold SyncJoin.units a B
  ring

end Six.EntranceReal.Stop
