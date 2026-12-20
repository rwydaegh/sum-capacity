import Six.MeanDegradePacking
import Six.MeanDegradeEnergy
import Six.SyncJoinLimits

/-! Any ordering of the high coordinates gives the same measured
marginal cost and the normalized high power. The other coordinates
of the second source may be coupled arbitrarily with this block. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real Comparison SyncJoin AngleGeometry
open scoped ENNReal RealInnerProductSpace

variable {n m l : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Space m} (φ : Space m ≃ₗᵢ[ℝ] Space l)

theorem normal_map (t : ℝ) :
    MeasurePreserving φ (normal m t) (normal l t) := by
  refine ⟨φ.continuous.measurable,?_⟩
  rw [normal, normal, Measure.map_map φ.continuous.measurable (by fun_prop),
    ← stdGaussian_map φ, Measure.map_map (by fun_prop) φ.continuous.measurable]
  congr 1
  funext z
  exact map_smul φ _ _

theorem marginal_transport {ν : Measure (Space l)}
    (hx : Measurable X) (hν : MeasurePreserving (φ ∘ X) μ ν) (p h : ℝ) :
    SyncJoin.marginal μ X p h = SyncJoin.marginal ν id p h := by
  have ht := hν.prod (normal_map φ h)
  have he : ((μ.prod (normal m h)).map (side X)).map φ = (ν.prod (normal l h)).map (side id) := by
    rw [Measure.map_map φ.continuous.measurable (side_meas hx), ← ht.map_eq,
      Measure.map_map (side_meas measurable_id) ht.measurable]
    congr 1
    funext z
    exact map_add φ _ _
  rw [SyncJoin.marginal, SyncJoin.marginal, kl_rearrange _ _ φ.toMeasurableEquiv]
  erw [he, (normal_map φ (p+h)).map_eq]

omit [IsProbabilityMeasure μ] in
theorem high_power {Z : Ω → Space (n+m)} (hi : MemLp Z 2 μ) :
    Setup.highPower (n := n) (m := m) μ Z =
      ∫ ω, ‖sndMap n m (Z ω)‖^2 ∂μ := by
  have he (z : Space (n+m)) (i : Fin m) : sndMap n m z i = z (Fin.natAdd n i) := by
    have hh := stack_right (unstack n m z).1 (unstack n m z).2 i
    change (unstack n m).symm (unstack n m z) (Fin.natAdd n i) = _ at hh
    rw [ContinuousLinearEquiv.symm_apply_apply] at hh
    exact hh.symm
  have hj (i : Fin (n+m)) : Integrable (fun ω => (Z ω i)^2) μ := by
    simpa only [EuclideanSpace.basisFun_inner] using
      (hi.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin (n+m)) ℝ i)).integrable_sq
  simp only [Setup.highPower,SyncJoin.moment,EuclideanSpace.real_norm_sq_eq,he]
  exact (integral_finsetSum _ (fun i _ => hj (Fin.natAdd n i))).symm

theorem high_agreement {Z : Ω → Space (n+m)} (hz : Measurable Z) (hi : MemLp Z 2 μ)
    (ν : Measure (Space l)) (b : Heats)
    (hν : MeasurePreserving (φ ∘ sndMap n m ∘ Z) μ (highWord ν b)) :
    SyncJoin.marginal μ (sndMap n m ∘ Z) 1 1.6 = highLoss ν b ∧
    Setup.highPower (n := n) (m := m) μ Z = energy (highWord ν b) := by
  refine ⟨(marginal_transport φ ((sndMap n m).continuous.measurable.comp hz) hν 1 1.6).trans
    (marginal_eq ν b).symm,?_⟩
  rw [high_power hi, energy, ← hν.map_eq, integral_map hν.measurable.aemeasurable (by fun_prop)]
  simp only [Function.comp_apply,LinearIsometryEquiv.norm_map]

end Six.MeanDegrade
