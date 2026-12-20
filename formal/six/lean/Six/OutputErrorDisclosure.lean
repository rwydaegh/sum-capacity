import Six.OutputErrorRisk
import Six.HeatShift

/-! # The cost of conditioning on a noisy prediction target

Adding noise to a function of the observed data costs no new
information about a tag. Comparing this signal with the target
charges exactly the risk of that predictor divided by the heat.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Entropy Letters.Channel MeasureTheory ProbabilityTheory Label
  FineInformation Finset Real HeatShift InformationTheory
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

section Known
variable {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] [MeasurableSpace β] {n : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    {U : Ω → β} {L : Ω → α}

theorem known (hU : Measurable U) (hL : Measurable L) {f : β → Space n} (hf : Measurable f) :
    conditionalInfo ν U (f ∘ U) L = 0 := by
  let G := fun y => (y,f y)
  have hg : Measurable G := measurable_id.prodMk hf
  let K := condDistrib L U ν
  have he : ((ν.map U) ⊗ₘ K).map (Prod.map G id) =
      ((ν.map U).map G) ⊗ₘ Kernel.prodMkRight (Space n) K := by
    ext s hs
    rw [Measure.map_apply (hg.prodMap measurable_id) hs,
      Measure.compProd_apply (hs.preimage (hg.prodMap measurable_id)),
      Measure.compProd_apply hs,lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
    rfl
  unfold K at he
  rw [compProd_map_condDistrib hU.aemeasurable hL.aemeasurable,
    Measure.map_map (hg.prodMap measurable_id) (hU.prodMk hL),Measure.map_map hg hU] at he
  unfold conditionalInfo
  change klDiv (ν.map ((Prod.map G id) ∘ (fun ω => (U ω,L ω))))
    ((ν.map (G ∘ U)) ⊗ₘ Kernel.prodMkRight (Space n) (condDistrib L U ν)) = 0
  rw [he, klDiv_self]

theorem disclosure (hU : Measurable U) (hL : Measurable L)
    {f : β → Space n} (hf : Measurable f) {m : Ω → Space n} (hm : Measurable m)
    {t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun z => ‖f (U z) - m z‖^2) ν) :
    conditionalInfo (ν.prod (GaussianInputs.normal n t)) (U ∘ Prod.fst)
      (fun z => m z.1 + z.2) (L ∘ Prod.fst) ≤
      ENNReal.ofReal ((∫ z, ‖f (U z) - m z‖^2 ∂ν) / (2*t)) := by
  have hr (z : Ω) : ‖m z - (f ∘ U) z‖^2 = ‖f (U z) - m z‖^2 := by rw [norm_sub_rev]; rfl
  have hc := conditional_information ν hU hL (hf.comp hU) hm ht
    (by simp_rw [hr]; exact hi)
  rw [known ν hU hL hf,zero_add] at hc
  simp_rw [hr] at hc
  exact hc

end Known

section Trials

variable {α : Type} [MeasurableSpace α] {n : ℕ} {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (X : ι → Space n) (P : α → Law ι) (K : Kernel α ι) [IsMarkovKernel K]
    (ρ : Measure α) [IsProbabilityMeasure ρ]

local notation "γ" => stdGaussian (Space n)

def draw (n : ℕ) := (ρ ⊗ₘ K).prod (stdGaussian (Space n))

instance draw_prob : IsProbabilityMeasure (draw (n := n) K ρ) := by
  unfold draw
  infer_instance

def clean (z : (α × ι) × Space n) := X z.1.2 + z.2
def target (z : (α × ι) × Space n) := center X (P z.1.1).prob

theorem clean_meas : Measurable (clean (α := α) X) :=
  ((measurable_of_finite X).comp measurable_fst.snd).add measurable_snd

omit [MeasurableSingletonClass ι] in
theorem target_meas (hP : Measurable (fun a => (P a).prob)) : Measurable (target X P) := by
  unfold target center
  exact Finset.measurable_fun_sum _ fun i _ =>
    (((measurable_pi_apply i).comp hP).comp measurable_fst.fst).smul measurable_const

theorem trial_cost (hP : Measurable (fun a => (P a).prob)) (hK : ∀ a, K a = (P a).dist)
    (f : Estimator n) :
    let R := fun z => ‖f.eval (clean X z) - target X P z‖^2
    Integrable R (draw K ρ n) ∧ (∫ z, R z ∂draw K ρ n) = ∫ a, trialRisk X f (P a).prob ∂ρ := by
  intro R
  have hc : MemLp (clean X) 2 (draw K ρ n) := by
    have hu : MemLp (fun z : (α × ι) × Space n => X z.1.2) 2 (draw K ρ n) :=
      MemLp.of_bound ((measurable_of_finite X).comp measurable_fst.snd).aestronglyMeasurable
        ‖X‖ (ae_of_all _ fun z => norm_le_pi_norm X z.1.2)
    exact hu.add ((IsGaussian.memLp_two_id (μ := γ)).comp_measurePreserving measurePreserving_snd)
  have ht : MemLp (target X P) 2 (draw K ρ n) := by
    refine MemLp.of_bound (target_meas X P hP).aestronglyMeasurable ‖X‖ (ae_of_all _ fun z => ?_)
    let p := P z.1.1
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, p.prob j * ‖X‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul,Real.norm_of_nonneg (p.nonneg j)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm X j) (p.nonneg j)
      _ = _ := by rw [← Finset.sum_mul,p.total,one_mul]
  have hi : Integrable R (draw K ρ n) := ((f.map_lp hc).sub ht).norm.integrable_sq
  change Integrable R ((ρ ⊗ₘ K).prod γ) at hi
  refine ⟨hi,?_⟩
  rw [draw,integral_prod _ hi,Measure.integral_compProd hi.integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  rw [hK,Law.integral_dist]
  rfl

end Trials

end Six.OutputError
