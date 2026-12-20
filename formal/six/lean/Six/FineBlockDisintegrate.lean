import Six.FineBlockDrop

/-! Disintegrate the conditional divergence into finite-letter
divergences at the individual labels, retaining the continuous pilot. -/
noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
  FineInformation
open scoped ENNReal ProbabilityTheory

variable {α β κ ι F : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype κ] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n)) (Q : κ → ℝ)
    (X : ι → Space n) (K : Kernel β (α × ι)) [IsMarkovKernel K]
    {m : α → Space n} {t : ℝ}

theorem conditional_kl [MeasurableSpace F] [StandardBorelSpace F]
    (μ : Measure α) [IsProbabilityMeasure μ] (K R : Kernel α F)
    [IsMarkovKernel K] [IsMarkovKernel R] :
    klDiv (μ ⊗ₘ K) (μ ⊗ₘ R) = ∫⁻ x, klDiv (K x) (R x) ∂μ := by
  by_cases ha : μ ⊗ₘ K ≪ μ ⊗ₘ R
  · rw [klDiv_eq_lintegral_klFun_of_ac ha, Measure.lintegral_compProd (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ha.kernel_of_compProd,
      Measure.ae_ae_of_ae_compProd (rnDeriv_measure_compProd_right μ K R)] with x hx hx'
    rw [klDiv_eq_lintegral_klFun_of_ac hx]
    refine lintegral_congr_ae ?_
    filter_upwards [hx', Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := R) (a := x)]
      with y hy hy'
    rw [hy, hy']
  · rw [klDiv_of_not_ac ha]
    symm
    by_contra ht
    apply ha
    refine Measure.absolutelyContinuous_compProd_iff'.mpr ⟨Measure.AbsolutelyContinuous.rfl, ?_⟩
    filter_upwards [ae_lt_top (measurable_kl K R) ht] with i hi
    exact (klDiv_ne_top_iff.mp hi.ne).1

def classRead (X : ι → Space n) (m : α → Space n) (a : α) (z : ι × Space n) :=
  X z.1 - m a + z.2

def classLaw (X : ι → Space n) (m : α → Space n) (P : Kernel α ι) (t : ℝ) :=
  (Kernel.id.prod (P.prod (Kernel.const α (normal n t)))).map
    (fun z => classRead X m z.1 z.2)

theorem classRead_meas (hm : Measurable m) :
    Measurable (fun z : α × (ι × Space n) => classRead X m z.1 z.2) :=
  (((measurable_of_finite X).comp measurable_snd.fst).sub (hm.comp measurable_fst)).add
    measurable_snd.snd

theorem classLaw_eq (hm : Measurable m) (P : Kernel α ι) [IsMarkovKernel P] (t : ℝ) (a : α) :
    classLaw X m P t a = ((P a).prod (normal n t)).map (classRead X m a) := by
  rw [classLaw, Kernel.map_apply _ (classRead_meas X hm), Kernel.prod_apply,
    Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map (classRead_meas X hm) measurable_prodMk_left]
  rfl

theorem heated_split (hm : Measurable m) (t : ℝ) (i : β)
    (ρ : Measure α) [IsProbabilityMeasure ρ] (P : Kernel α ι) [IsMarkovKernel P]
    (hK : K i = ρ ⊗ₘ P) :
    heated X K hm t i = ρ ⊗ₘ classLaw X m P t := by
  have hp : IsMarkovKernel (classLaw X m P t) := Kernel.IsMarkovKernel.map _ (classRead_meas X hm)
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have h := residual_meas X hm
  erw [heated_eq, hK, lintegral_map hφ h, lintegral_prod _ (hφ.comp h).aemeasurable,
    Measure.lintegral_compProd (hφ.comp h).lintegral_prod_right', Measure.lintegral_compProd hφ]
  refine lintegral_congr fun a => ?_
  have hg : Measurable (fun z => φ (a,z)) := hφ.comp measurable_prodMk_left
  have hc : Measurable (classRead X m a) := (classRead_meas X hm).comp measurable_prodMk_left
  erw [classLaw_eq X hm, lintegral_map hg hc, lintegral_prod _ (hg.comp hc).aemeasurable]
  rfl

theorem class_cost (hm : Measurable m) (ht : 0 < t) (hQ : ∀ i, 0 ≤ Q i)
    (P : Kernel α ι) [IsMarkovKernel P] (post : α → Law ι) (hp : ∀ a, P a=(post a).dist) (a : α) :
    2 * klDiv (classLaw X m P t a) (HeatBlocks.gaussian e (fun j => Q j + t)) =
      ENNReal.ofReal (HeatBlocks.D e (post a) (fun j => X j - m a) Q (fun _ => t)) := by
  have he : classLaw X m P t a =
      HeatBlocks.law e (post a) (fun j => X j - m a) (fun _ => t) := by
    have hg : MeasurePreserving (fun w : Space n => √t • w) (stdGaussian (Space n))
        (normal n t) := ⟨by fun_prop,rfl⟩
    have hx : Measurable (classRead X m a) := (classRead_meas X hm).comp measurable_prodMk_left
    have hu := (MeasurePreserving.id (post a).dist).prod hg
    rw [classLaw_eq X hm, hp, ← hu.map_eq, Measure.map_map hx hu.measurable, HeatBlocks.law]
    congr 1
    funext w
    exact congrArg (X w.1 - m a + ·) (FineRotation.diag_const e (√t) w.2).symm
  rw [he, HeatBlocks.D_kl e _ _ Q (fun _ => t) (fun _ => ht)
    (fun j => add_pos_of_nonneg_of_pos (hQ j) ht)]
  have htwo (d : ℝ) : 2 * ENNReal.ofReal (d/2) = ENNReal.ofReal d := by
    calc
      _ = ENNReal.ofReal (2*(d/2)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ = _ := by ring_nf
  exact htwo _

theorem divergence_eq (hm : Measurable m) (ht : 0 < t) (hQ : ∀ i, 0 ≤ Q i)
    (i : β) (ρ : Measure α) [IsProbabilityMeasure ρ] (P : Kernel α ι) [IsMarkovKernel P]
    (post : α → Law ι) (hK : K i = ρ ⊗ₘ P) (hp : ∀ a, P a=(post a).dist) :
    divergence e (fun j => Q j + t) (heated X K hm t i) =
      ∫⁻ a, ENNReal.ofReal (HeatBlocks.D e (post a) (fun j => X j - m a) Q (fun _=>t)) ∂ρ := by
  have hL : IsMarkovKernel (classLaw X m P t) := Kernel.IsMarkovKernel.map _ (classRead_meas X hm)
  rw [divergence, heated_split X K hm t i ρ P hK, Measure.fst_compProd, ← Measure.compProd_const,
    conditional_kl, ← lintegral_const_mul' 2 _ (by norm_num)]
  exact lintegral_congr (class_cost e Q X hm ht hQ P post hp)

end Six.FineBlock
