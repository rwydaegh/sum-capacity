import Six.OutputErrorKernel

/-! # Conditional support and projection for any Gaussian mixture

All samples use a common law. The score is a function of the side
observation and the noisy vector. Replacing it by the Gaussian noise
in a test pairing is valid for any observable test in L².
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real EntranceReal
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B]
    (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B Ω) [IsMarkovKernel K]
    {X Y : Ω → E}

local notation "γ" => stdGaussian E
local notation "M" => experiment ν K E
local notation "S" => (mixed K X ∘ view X)

theorem noise_lp : MemLp (fun z : B × Ω × E => z.2.2) 2 M := by
  have hm : MeasurePreserving (fun z : B × Ω × E => z.2.2) M γ := by
    refine ⟨measurable_snd.snd,?_⟩
    ext A hA
    rw [Measure.map_apply measurable_snd.snd hA,experiment,
      Measure.compProd_apply (hA.preimage measurable_snd.snd)]
    simp only [Kernel.prod_apply,Kernel.const_apply]
    have he (b) : (K b).prod γ ((Prod.mk b) ⁻¹' ((fun z : B × Ω × E => z.2.2) ⁻¹' A)) =
        γ A := by
      change ((K b).prod γ) (Prod.snd ⁻¹' A) = γ A
      rw [← Measure.map_apply measurable_snd hA,Measure.map_snd_prod,measure_univ,one_smul]
    simp_rw [he]
    rw [lintegral_const,measure_univ,mul_one]
  exact IsGaussian.memLp_two_id.comp_measurePreserving hm

theorem conditional_regression (hX : Measurable X)
    {G : B × E → E} (hG : Measurable G) (hg : MemLp (G ∘ view X) 2 M) :
    (∫ z, ⟪S z, (G ∘ view X) z⟫ ∂M) = ∫ z, ⟪z.2.2,(G ∘ view X) z⟫ ∂M := by
  have hn := noise_lp (E := E) ν K
  have hh := Heat.pair_int (mixed_lp ν K X hX) hg
  have hj := Heat.pair_int hn hg
  have hf := (Measure.integrable_compProd_iff (μ := ν) (κ := K.prod (Kernel.const B γ))
    hg.norm.integrable_sq.1).mp hg.norm.integrable_sq
  unfold experiment at hh hj ⊢
  rw [Measure.integral_compProd hh,Measure.integral_compProd hj]
  refine integral_congr_ae ?_
  filter_upwards [hf.1] with b hb
  simp only [Kernel.prod_apply,Kernel.const_apply] at hb ⊢
  let F (z) := G (b,z)
  have hm : Measurable F := hG.comp measurable_prodMk_left
  apply Mixture.regression (K b) X hX F hm
  exact (memLp_two_iff_integrable_sq_norm
    (hm.comp ((hX.comp measurable_fst).add measurable_snd)).aestronglyMeasurable).mpr hb

theorem latent_lp (hi : MemLp X 2 (K ∘ₘ ν)) :
    MemLp (fun z : B × Ω × E => X z.2.1) 2 M := by
  have hm : MeasurePreserving (fun z : B × Ω × E => z.2.1) M (K ∘ₘ ν) := by
    refine ⟨measurable_snd.fst,?_⟩
    ext A hA
    rw [Measure.map_apply measurable_snd.fst hA,experiment,
      Measure.compProd_apply (hA.preimage measurable_snd.fst),Measure.bind_apply hA K.aemeasurable]
    refine lintegral_congr fun b => ?_
    rw [Kernel.prod_apply,Kernel.const_apply]
    change ((K b).prod γ) (Prod.fst ⁻¹' A) = K b A
    rw [← Measure.map_apply measurable_fst hA,Measure.map_fst_prod,measure_univ,one_smul]
  exact hi.comp_measurePreserving hm

theorem slice_int {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {η : Measure α} [SFinite η] {L : Kernel α β} [IsSFiniteKernel L]
    {f : α × β → ℝ} (hf : Integrable f (η ⊗ₘ L)) :
    Integrable (fun x => ∫ y, f (x,y) ∂L x) η := by
  rw [Measure.compProd] at hf
  simpa only [Kernel.prodMkLeft_apply,Kernel.const_apply] using hf.integral_compProd

theorem conditional_support (hX : Measurable X) (hY : Measurable Y)
    (hi : MemLp X 2 (K ∘ₘ ν)) (hj : MemLp Y 2 (K ∘ₘ ν)) :
    2*Smoothed.conditional ν K Y - 2*Smoothed.conditional ν K X ≤
      2 * (∫ z, ⟪S z,Y z.2.1-X z.2.1⟫ ∂M) + ∫ z, ‖Y z.2.1-X z.2.1‖^2 ∂M := by
  have hd : MemLp (fun z : B × Ω × E => Y z.2.1-X z.2.1) 2 M :=
    (latent_lp ν K hj).sub (latent_lp ν K hi)
  have hp := Heat.pair_int (mixed_lp ν K X hX) hd
  have hq := hd.norm.integrable_sq
  have hu := Smoothed.conditional_integrable hX hi.norm.integrable_sq
  have hv := Smoothed.conditional_integrable hY hj.norm.integrable_sq
  unfold experiment at hp hq ⊢
  unfold Smoothed.conditional
  rw [Measure.integral_compProd hp,Measure.integral_compProd hq,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub (hv.const_mul 2) (hu.const_mul 2),
    ← integral_add ((slice_int hp).const_mul 2) (slice_int hq)]
  refine integral_mono_ae ((hv.const_mul 2).sub' (hu.const_mul 2))
    (((slice_int hp).const_mul 2).fun_add (slice_int hq)) ?_
  filter_upwards [Measure.ae_integrable_of_integrable_comp hi.norm.integrable_sq,
    Measure.ae_integrable_of_integrable_comp hj.norm.integrable_sq] with b hb hc
  simp only [Kernel.prod_apply,Kernel.const_apply]
  exact support (K b) hX hY
    ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr hb)
    ((memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr hc) (Mixture.score_lp (K b) X hX)

end Six.OutputError
