import Six.OutputSecondDisclose
import Six.PilotSeed

/-! Testing the posterior table after forgetting the label recovers
the original pilot posterior. The discrete divergence is unchanged
by the injective symbol map and by any reordering of the pilot. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Entropy MeasureTheory ProbabilityTheory InformationTheory Label Finset
open scoped ENNReal ProbabilityTheory

variable {ι α R : Type} [Fintype ι] [Fintype α] [MeasurableSpace ι] [MeasurableSpace α]
    [MeasurableSingletonClass ι] [MeasurableSingletonClass α] [MeasurableSpace R]

omit [MeasurableSingletonClass ι] in
def priorLaw (p : R → Law ι) (hp : Measurable (fun z => (p z).prob)) : Kernel R ι where
  toFun z := (p z).dist
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Law.dist,Measure.sum_apply _ hs,smul_apply,smul_eq_mul,tsum_fintype]
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hp).ennreal_ofReal.mul measurable_const

instance priorLaw_markov (p : R → Law ι) (hp : Measurable (fun z => (p z).prob)) :
    IsMarkovKernel (priorLaw p hp) where
  isProbabilityMeasure z := inferInstanceAs (IsProbabilityMeasure (p z).dist)

private theorem test_law (p : Law ι) (f : ι → ℝ≥0∞) :
    (∫⁻ i, f i ∂p.dist) = ∑ i, ENNReal.ofReal (p.prob i) * f i := by
  simp only [Law.dist,lintegral_sum_measure,lintegral_smul_measure,lintegral_dirac,
    tsum_fintype,smul_eq_mul]

theorem forget_label (ν : Measure R) [IsProbabilityMeasure ν]
    (p : R → Law ι) (hp : Measurable (fun z => (p z).prob)) (s : ∀ z, Split (p z) α)
    (W : Kernel R α) (P : Kernel (R × α) ι) [IsMarkovKernel W] [IsMarkovKernel P]
    (hw : ∀ z, W z = (s z).weight.dist) (hP : ∀ z, P z = ((s z.1).post z.2).dist) :
    ((ν ⊗ₘ W) ⊗ₘ P).map (fun z => (z.1.1,z.2)) = ν ⊗ₘ priorLaw p hp := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h : Measurable (fun z : (R × α) × ι => f (z.1.1,z.2)) :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd)
  rw [lintegral_map hf (measurable_fst.fst.prodMk measurable_snd),
    Measure.lintegral_compProd h,Measure.lintegral_compProd
      (h.lintegral_kernel_prod_right' (κ := P)),Measure.lintegral_compProd hf]
  refine lintegral_congr fun z => ?_
  rw [hw,test_law]
  change _ = ∫⁻ i, f (z,i) ∂(p z).dist
  simp only [hP,test_law,mul_sum,← mul_assoc,← ENNReal.ofReal_mul ((s z).weight.nonneg _)]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg
    (fun a _ => mul_nonneg ((s z).weight.nonneg a) (((s z).post a).nonneg i)),(s z).mix]

variable {Ω U E : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Nonempty ι]

theorem symbol_reference (μ : Measure Ω) (ν : Measure R) [IsProbabilityMeasure ν]
    (P : Kernel R ι) [IsMarkovKernel P] (Q : Measure ι) [IsProbabilityMeasure Q]
    (e : R ≃ᵐ U) {σ : ι → E} (hσ : Function.Injective σ) {K : Ω → R} {I : Ω → ι}
    (hk : Measurable K) (hi : Measurable I)
    (hj : μ.map (fun z => (K z,I z)) = ν ⊗ₘ P) :
    givenD μ (e ∘ K) (σ ∘ I) (Q.map σ) = klDiv (ν ⊗ₘ P) (ν.prod Q) := by
  have hm : MeasurableEmbedding σ :=
    ⟨hσ,measurable_of_finite _,fun s _ => (s.toFinite.image σ).measurableSet⟩
  let f := Prod.map (⇑e) σ
  let g := Prod.map (⇑e.symm) hm.invFun
  have hf : Measurable f := e.measurable.prodMap hm.measurable
  have hg : Measurable g := e.symm.measurable.prodMap hm.measurable_invFun
  have he : g ∘ f = id := by
    funext z
    exact Prod.ext (e.symm_apply_apply z.1) (hm.leftInverse_invFun z.2)
  have hl := congrArg Measure.fst hj
  rw [Measure.fst_map_prodMk hk hi,Measure.fst_compProd] at hl
  have hs : μ.map (fun z => (e (K z),σ (I z))) = (ν ⊗ₘ P).map f := by
    rw [← hj,Measure.map_map hf (hk.prodMk hi)]
    rfl
  have hq : (μ.map (e ∘ K)).prod (Q.map σ) = (ν.prod Q).map f := by
    rw [← Measure.map_map e.measurable hk,hl,Measure.map_prod_map ν Q e.measurable hm.measurable]
  unfold givenD
  simp only [Function.comp_apply]
  rw [hs,hq]
  refine le_antisymm (klDiv_map_le _ _ hf) ?_
  have h := klDiv_map_le ((ν ⊗ₘ P).map f) ((ν.prod Q).map f) hg
  rwa [Measure.map_map hg hf,Measure.map_map hg hf,he,Measure.map_id,Measure.map_id] at h

end Six.OutputSecond
