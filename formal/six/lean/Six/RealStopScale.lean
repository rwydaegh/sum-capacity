import Six.HeatBlocksLaw

/-! A diagonal change of units in the active coordinates. The reference
measure of the side reading is arbitrary. In particular it can be the
side law itself, in which case the density is conditional. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory HeatBlocks FineRotation Real Finset
open scoped ENNReal RealInnerProductSpace

variable {κ E A Ω : Type} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (B : κ → ℝ)
    (hB : ∀ i, 0 < B i)

def jacobian := ∏ i, √(B i)

include hB in
theorem jacobian_pos : 0 < jacobian B :=
  prod_pos fun i _ => sqrt_pos.mpr (hB i)

include hB in
theorem log_jacobian : 2 * log (jacobian B) = ∑ i, log (B i) := by
  rw [jacobian, log_prod (fun i _ => (sqrt_pos.mpr (hB i)).ne'), mul_sum]
  exact sum_congr rfl fun i _ => by rw [log_sqrt (hB i).le]; ring

theorem determinant : LinearMap.det (rootMap e B).toLinearMap = jacobian B := by
  classical
  have he : LinearMap.toMatrix e.toBasis e.toBasis (rootMap e B).toLinearMap =
      Matrix.diagonal (fun i => √(B i)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    change ⟪e i, FineRotation.diag e (fun i => √(B i)) (e j)⟫ = _
    rw [diag_inner, e.inner_eq_ite]
    by_cases h : i = j <;> simp [h]
  rw [← LinearMap.det_toMatrix e.toBasis, he, Matrix.det_diagonal]
  rfl

def scaled (x : A × E) := (x.1, rootMap e B x.2)
def pdf (g : A × E → ℝ) (x : A × E) :=
  (jacobian B)⁻¹ * g (x.1, inverseRoot e B x.2)

variable [MeasurableSpace A] [MeasurableSpace E] [BorelSpace E]
    {g : A × E → ℝ}

theorem measurable_scaled : Measurable (scaled (A := A) e B) :=
  measurable_fst.prodMk ((rootMap e B).continuous.measurable.comp measurable_snd)

theorem measurable_pdf (hg : Measurable g) : Measurable (pdf e B g) :=
  measurable_const.mul (hg.comp (measurable_fst.prodMk
    ((inverseRoot e B).continuous.measurable.comp measurable_snd)))

omit [MeasurableSpace A] [MeasurableSpace E] [BorelSpace E] in
include hB in
theorem pdf_pos (hp : ∀ z, 0 < g z) (z : A × E) : 0 < pdf e B g z :=
  mul_pos (inv_pos.mpr (jacobian_pos B hB)) (hp _)

omit [MeasurableSpace A] [MeasurableSpace E] [BorelSpace E] in
include hB in
theorem loss (z : A × E) (hp : 0 < g z) :
    -log (pdf e B g (scaled e B z)) = -log (g z) + log (jacobian B) := by
  simp only [pdf, scaled, inv_rootMap e B hB, Prod.mk.eta]
  rw [log_mul (inv_pos.mpr (jacobian_pos B hB)).ne' hp.ne', log_inv]
  ring

variable [FiniteDimensional ℝ E] (ν : Measure A)

include hB in
theorem map_reference :
    (ν.prod volume).map (scaled e B) =
      ENNReal.ofReal ((jacobian B)⁻¹) • (ν.prod volume) := by
  have hd : (volume : Measure E).map (rootMap e B) =
      ENNReal.ofReal ((jacobian B)⁻¹) • volume := by
    have hu := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (f := (rootMap e B).toLinearMap) ((determinant e B).trans_gt (jacobian_pos B hB)).ne'
    rw [determinant, abs_of_pos (inv_pos.mpr (jacobian_pos B hB))] at hu
    exact hu
  change (ν.prod volume).map (Prod.map id (rootMap e B)) = _
  rw [← Measure.map_prod_map ν volume measurable_id (rootMap e B).continuous.measurable,
    Measure.map_id, hd, Measure.prod_smul_right]

include hB in
theorem map_density (hg : Measurable g) :
    ((ν.prod volume).withDensity (fun z => ENNReal.ofReal (g z))).map (scaled e B) =
      (ν.prod volume).withDensity (fun z => ENNReal.ofReal (pdf e B g z)) := by
  let f (z : A × E) := ENNReal.ofReal (g (z.1, inverseRoot e B z.2))
  have hm : Measurable f := (hg.comp (measurable_fst.prodMk
    ((inverseRoot e B).continuous.measurable.comp measurable_snd))).ennreal_ofReal
  have h := measurable_scaled (A := A) e B
  have he : ((ν.prod volume).withDensity (fun z => ENNReal.ofReal (g z))).map (scaled e B) =
      ((ν.prod volume).map (scaled e B)).withDensity f := by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_map (hm.indicator hs) h,
      Measure.map_apply h hs, withDensity_apply _ (hs.preimage h),
      ← lintegral_indicator (hs.preimage h)]
    apply lintegral_congr
    intro z
    simp [f, Set.indicator, scaled, inv_rootMap e B hB]
    rfl
  rw [he, map_reference e B hB, withDensity_smul_measure, ← withDensity_smul _ hm]
  congr 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, pdf, f,
    ENNReal.ofReal_mul (inv_pos.mpr (jacobian_pos B hB)).le]

variable [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → A × E}

include hB in
theorem law (hg : Measurable g)
    (hy : HasLaw Y ((ν.prod volume).withDensity (fun z => ENNReal.ofReal (g z))) μ) :
    HasLaw (scaled e B ∘ Y)
      ((ν.prod volume).withDensity (fun z => ENNReal.ofReal (pdf e B g z))) μ :=
  HasLaw.comp ⟨(measurable_scaled e B).aemeasurable, map_density e B hB ν hg⟩ hy

omit [MeasurableSpace A] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
include hB in
theorem entropy [IsProbabilityMeasure μ] (hp : ∀ᵐ w ∂μ, 0 < g (Y w))
    (hi : Integrable (fun w => -log (g (Y w))) μ) :
    Integrable (fun w => -log (pdf e B g (scaled e B (Y w)))) μ ∧
    2 * (∫ w, -log (pdf e B g (scaled e B (Y w))) ∂μ) =
      2 * (∫ w, -log (g (Y w)) ∂μ) + ∑ i, log (B i) := by
  have he : (fun w => -log (pdf e B g (scaled e B (Y w)))) =ᵐ[μ]
      fun w => -log (g (Y w)) + log (jacobian B) := by
    filter_upwards [hp] with w hw using loss e B hB (Y w) hw
  refine ⟨(hi.fun_add (integrable_const _)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hi (integrable_const _), integral_const,
    probReal_univ, one_smul, mul_add, log_jacobian B hB]

end Six.EntranceReal.Stop
