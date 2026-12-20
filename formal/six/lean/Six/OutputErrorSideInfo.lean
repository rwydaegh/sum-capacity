import Six.OutputErrorDisclosure
import Six.OutputErrorContinuous

/-! # Information paid for disclosing the mean, given both clean blocks

The estimator is allowed to depend on the pilot reading. The upper
bound holds in each pilot fiber, so no measurable choice of an
optimizer is needed when these inequalities are integrated.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Entropy Letters.Channel MeasureTheory ProbabilityTheory Label
  FineInformation PilotCharge Real Finset HeatShift InformationTheory
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {α ι : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (X : ι → Space n) (P : α → Law ι) (K : Kernel α ι) [IsMarkovKernel K]
    (ρ : Measure α) [IsProbabilityMeasure ρ]

/-- Tag information in the additional reading after the true block
has already been observed with unit noise. -/
def extraInfo (w : ℝ) :=
  conditionalInfo ((draw K ρ n).prod (GaussianInputs.normal n w))
    (clean X ∘ Prod.fst) (fun z => target X P z.1 + z.2)
    (fun z => z.1.1.1)

theorem info_cost (hP : Measurable (fun a => (P a).prob)) (hK : ∀ a, K a = (P a).dist)
    (f : Estimator n) {w : ℝ} (hw : 0 < w) :
    extraInfo X P K ρ w ≠ ∞ ∧
    2*w*(extraInfo X P K ρ w).toReal ≤ ∫ a, trialRisk X f (P a).prob ∂ρ := by
  obtain ⟨hi,he⟩ := trial_cost X P K ρ hP hK f
  have hc := disclosure (draw K ρ n) (clean_meas X)
    measurable_fst.fst f.measurable (target_meas X P hP) hw hi
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc,?_⟩
  have hn : 0 ≤ ∫ z, ‖f.eval (clean X z) - target X P z‖^2 ∂draw K ρ n :=
    integral_nonneg (fun _ => sq_nonneg _)
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  rw [ENNReal.toReal_ofReal (div_nonneg hn (by positivity))] at ht
  rw [← he,mul_comm (2*w),← le_div_iff₀ (by positivity : 0 < 2*w)]
  exact ht

def translate (f : Estimator n) (a : Space n) : Estimator n where
  eval y := f.eval (y - a) + a
  measurable := (f.measurable.comp (measurable_id.sub measurable_const)).add measurable_const
  map_lp h := (f.map_lp (h.sub (memLp_const a))).add (memLp_const a)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem translate_risk (p q : Law ι) (f : Estimator n) :
    trialRisk X (translate f (center X p.prob)) q.prob =
      trialRisk (ShiftLaw.center p X) f q.prob := by
  have hc : center (ShiftLaw.center p X) q.prob = center X q.prob - center X p.prob := by
    simp only [center,ShiftLaw.center,smul_sub,sum_sub_distrib,← sum_smul,q.total,one_smul]
  unfold trialRisk
  rw [hc]
  refine sum_congr rfl fun i _ => congrArg (q.prob i * ·) ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [translate,ShiftLaw.center]
  rw [add_sub_right_comm]
  congr 2
  unfold center
  abel

variable (x : Word n) (F : Design x)

theorem fiber_cost (p : Law (Fin F.count)) (Z : α → Law (Fin F.count))
    (L : Kernel α (Fin F.count)) [IsMarkovKernel L]
    {ξ w : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1) (hw : 0 < w)
    (hQ : ∀ l, 0 ≤ F.Q l) (hQ' : ∀ l, F.Q l ≤ 1)
    (hZ : Measurable (fun a => (Z a).prob)) (hL : ∀ a, L a = (Z a).dist)
    (hm : ∀ i, ∫ a, (Z a).prob i ∂ρ = p.prob i) :
    2*w*(extraInfo F.symbol Z L ρ w).toReal ≤
      predictK ξ * (observedInfo x F p ρ Z 1 - observedInfo x F p ρ Z (1+ξ) +
        ∫ a, classD x F 1 (Z a).prob ∂ρ) := by
  apply continuous_prediction x F p ρ Z hξ hξ' hQ hQ' hZ hm
  intro f
  have hc := (info_cost F.symbol Z L ρ hZ hL (translate f (center F.symbol p.prob)) hw).2
  simp_rw [translate_risk] at hc
  exact hc

end Six.OutputError
