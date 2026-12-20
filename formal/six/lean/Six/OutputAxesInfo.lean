import Six.OutputAxesTag
import Six.OutputAxesFinite
import Six.FrameCleanData

/-! The mutual information paid for disclosing the sampled direct label
is precisely the difference of the two finite symbol entropies already
integrated in the selected table. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Entropy Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Label
  HeatShift PilotCharge Comparison Real
open scoped ENNReal ProbabilityTheory

variable {ι α R U E Ω : Type} [Fintype ι] [Fintype α] [MeasurableSpace ι] [MeasurableSpace α]
    [MeasurableSingletonClass ι] [MeasurableSingletonClass α] [MeasurableSpace R]
    [MeasurableSpace U] [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem table_difference (ν : Measure R) [IsProbabilityMeasure ν]
    (p : R → Law ι) (s : ∀ z, Split (p z) α)
    (hp : Measurable (fun z => (p z).prob))
    (hw : Measurable (fun z => (s z).weight.prob))
    (hq : Measurable (fun z a => ((s z).post a).prob))
    (W : Kernel R α) [IsMarkovKernel W] (hW : ∀ z, W z = (s z).weight.dist) :
    (∫ z, (s z).inputInfo ∂ν) / 2 =
      (∫ z, disc (p z).prob ∂ν) - ∫ z, disc ((s z.1).post z.2).prob ∂ν ⊗ₘ W := by
  have ha := integrable_posterior ν p hp continuous_disc.continuousOn
  have hb := integrable_avg s ν hw hq continuous_disc.continuousOn
  have hm : Measurable (fun z : R × α => ((s z.1).post z.2).prob) :=
    measurable_from_prod_countable_left fun a => (measurable_pi_apply a).comp hq
  have hc := integrable_posterior (ν ⊗ₘ W) (fun z => (s z.1).post z.2)
    hm continuous_disc.continuousOn
  rw [Measure.integral_compProd hc]
  simp only [hW,Law.integral_dist,smul_eq_mul,Split.inputInfo]
  rw [integral_const_mul,integral_sub ha hb]
  ring

theorem table_information [StandardBorelSpace ι] [StandardBorelSpace α] [Nonempty α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure R) [IsProbabilityMeasure ν]
    (p : R → Law ι) (s : ∀ z, Split (p z) α) (W : Kernel R α) (P : Kernel (R × α) ι)
    [IsMarkovKernel W] [IsMarkovKernel P]
    (hp : Measurable (fun z => (p z).prob))
    (hw : Measurable (fun z => (s z).weight.prob))
    (hq : Measurable (fun z a => ((s z).post a).prob))
    (hW : ∀ z, W z = (s z).weight.dist) (hP : ∀ z, P z = ((s z.1).post z.2).dist)
    (e : R ≃ᵐ U) {σ : ι → E} (hσ : Function.Injective σ)
    {K : Ω → R} {I : Ω → ι} {N : Ω → α} (hk : Measurable K)
    (hi : Measurable I) (hn : Measurable N)
    (hj : μ.map (fun z => ((K z,N z),I z)) = (ν ⊗ₘ W) ⊗ₘ P) :
    conditionalInfo μ (e ∘ K) (σ ∘ I) N = ENNReal.ofReal ((∫ z, (s z).inputInfo ∂ν)/2) := by
  let : Nonempty ι := Nonempty.map I (nonempty_of_isProbabilityMeasure μ)
  let Q := Fano.uniform ι
  let : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let : IsProbabilityMeasure (Q.map σ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite σ).aemeasurable).mpr inferInstance
  have h₀ : μ.map (fun z => (K z,I z)) = ν ⊗ₘ priorLaw p hp := by
    rw [← forget_label ν p hp s W P hW hP,← hj,
      Measure.map_map (measurable_fst.fst.prodMk measurable_snd) ((hk.prodMk hn).prodMk hi)]
    rfl
  have h₁ := symbol_reference μ ν (priorLaw p hp) Q e hσ hk hi h₀
  have h₂ := symbol_reference μ (ν ⊗ₘ W) P Q (e.prodCongr (MeasurableEquiv.refl α)) hσ
    (hk.prodMk hn) hi hj
  have he : klDiv ((ν ⊗ₘ W) ⊗ₘ P) ((ν ⊗ₘ W).prod Q) =
      klDiv (ν ⊗ₘ priorLaw p hp) (ν.prod Q) + conditionalInfo μ (e ∘ K) (σ ∘ I) N :=
    h₂.symm.trans ((information_chain μ (Q.map σ) (e.measurable.comp hk)
      ((measurable_of_finite σ).comp hi) hn).trans (congrArg (· + _) h₁))
  have hm : Measurable (fun z : R × α => ((s z.1).post z.2).prob) :=
    measurable_from_prod_countable_left fun a => (measurable_pi_apply a).comp hq
  obtain ⟨hf,hu⟩ := finite_posterior ν (priorLaw p hp) p (fun _ => rfl) hp
  obtain ⟨hg,hv⟩ := finite_posterior (ν ⊗ₘ W) P (fun z => (s z.1).post z.2) hP hm
  have ht := (ENNReal.add_ne_top.mp (he.symm.trans_ne hg)).2
  have hh := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hf ht,hu,hv] at hh
  rw [← ENNReal.ofReal_toReal ht,table_difference ν p s hp hw hq W hW]
  exact congrArg ENNReal.ofReal (by linarith only [hh])

section Physical

variable {n : ℕ} {k : Constants} {v : Reference} {t : FrameClean.Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : FrameClean.Table t x d w j)

local notation "F" => FrameLabel.design d w j x v
local notation "ν" => law x k F
local notation "W" => PilotSeed.weightKernel T.s T.hw
local notation "Π₀" => PilotSeed.postKernel T.s T.hp
local notation "Φ" => Tag x F × Fin (Design.count F)

theorem label_info (e : Space (Design.dimK F) ≃ᵐ U) :
    HeatShift.conditionalInfo (((ν) ⊗ₘ W) ⊗ₘ Π₀)
      (fun z : Φ => e z.1.1) (fun z => (F).symbol z.2) (fun z => z.1.2) =
      ENNReal.ofReal (T.info / 2) := by
  have hp : Measurable (fun z => (prior x k F z).prob) :=
    (Label.pilotPrior_continuous x.p (centers x k F) (F).code).measurable
  exact table_information (((ν) ⊗ₘ W) ⊗ₘ Π₀) ν (prior x k F) T.s W Π₀ hp T.hw T.hp
    (fun _ => rfl) (fun _ => rfl) e (F).unique
    (K := fun z : Φ => z.1.1) (I := Prod.snd) (N := fun z => z.1.2)
    measurable_fst.fst measurable_snd measurable_fst.snd (Measure.map_id)

end Physical

end Six.OutputSecond
