import Six.EntranceRealScore
import Six.LabelIntegral
import Six.SplitInfo

/-! Regularity for a refined posterior. The translation uses the
original posterior mean, while the probabilities inside the conditional
divergence can use the additional observations. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory HeatBlocks FineDiagonal Letters Letters.Entropy Label
open scoped RealInnerProductSpace

variable {ι κ E Ω : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω]
    (e : OrthonormalBasis κ ℝ E) (Q : κ → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p q : Ω → Law ι) (V : ι → E)

theorem regular_refined (hp : Measurable (fun w => (p w).prob))
    (hq : Measurable (fun w => (q w).prob)) :
    Regular e Q μ p (fun w i => V i - ∑ j, (q w).prob j • V j) := by
  intro T
  let A (w : Ω) := ((p w).prob, (q w).prob)
  let m (z : (ι → ℝ) × (ι → ℝ)) := ∑ j, z.2 j • V j
  let f (z : (ι → ℝ) × (ι → ℝ)) :=
    (∑ i, (Real.log (Q i + T i) +
      ((∑ j, z.1 j * ⟪e i, V j - m z⟫ ^ 2) + T i) / (Q i + T i) - 1)) -
    (2 * gaussian (centers e V T) z.1 + (∑ i, Real.log (T i)) -
      (Module.finrank ℝ E : ℝ) * (1 + Real.log (2 * Real.pi)))
  have he (w : Ω) : D e (p w) (fun i => V i - ∑ j, (q w).prob j • V j) Q T =
      f (A w) := by
    have hc : centers e (fun i => V i - ∑ j, (q w).prob j • V j) T =
        fun i => centers e V T i -
          FineRotation.diag e (fun j => (Real.sqrt (T j))⁻¹) (m (A w)) := by
      funext i
      exact map_sub _ _ _
    unfold D HeatBlocks.H
    erw [hc, entropy_sub (p w) (centers e V T) _]
    simp only [f, A, gaussian_eq]
    rfl
  simp_rw [he]
  have hm : Continuous m := by unfold m; fun_prop
  have ha : Measurable A := hp.prodMk hq
  let L := FiniteLabels.laws ι ×ˢ FiniteLabels.laws ι
  have hL : IsCompact L := (compact_laws ι).prod (compact_laws ι)
  have hc : ContinuousOn (fun z : (ι → ℝ) × (ι → ℝ) =>
      gaussian (centers e V T) z.1) L :=
    (FiniteLabels.continuousOn_entropy _).comp continuous_fst.continuousOn
      (fun _ hz => hz.1)
  have hf : ContinuousOn f L := by
    refine ContinuousOn.sub ?_ (((continuousOn_const.mul hc).add continuousOn_const).sub
      continuousOn_const)
    apply Continuous.continuousOn
    refine continuous_finsetSum _ fun i _ => (continuous_const.add
      ((Continuous.add ?_ continuous_const).div_const _)).sub continuous_const
    exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_fst).mul
      ((continuous_const.inner (continuous_const.sub hm)).pow 2)
  have hmem : ∀ᵐ z ∂μ.map A, z ∈ L := by
    refine (ae_map_iff ha.aemeasurable hL.measurableSet).mpr ?_
    exact ae_of_all _ fun w =>
      ⟨⟨(p w).nonneg,(p w).total⟩,⟨(q w).nonneg,(q w).total⟩⟩
  have hi : IntegrableOn f L (μ.map A) := hf.integrableOn_compact hL
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hi
  exact hi.comp_measurable ha

end Six.EntranceReal
