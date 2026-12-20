import Six.OutputErrorTotal
import Six.OutputErrorMeasurable
import Six.OutputErrorInputs

/-! # The pilot score cost in the output comparison

The added information is evaluated conditional on the original clean
observation. Its measurability and integrability hold on the actual
terminal experiment.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Entropy Letters.Channel MeasureTheory ProbabilityTheory Label
  FineInformation PilotCharge Real Finset HeatShift InformationTheory Comparison
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

section Kernel

variable {α β ι : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (X : ι → Space n) (P : α → Law ι) (K : Kernel α ι) [IsMarkovKernel K]
    (ρ : Kernel β α) [IsMarkovKernel ρ]

theorem info_meas (hP : Measurable (fun a => (P a).prob)) (w : ℝ) :
    Measurable (fun b => extraInfo X P K (ρ b) w) := by
  let R := ρ ⊗ₖ Kernel.prodMkLeft β K
  let G := R.prod (Kernel.const β (stdGaussian (Space n)))
  let M := G.prod (Kernel.const β (GaussianInputs.normal n w))
  have hr (b : β) : R b = ρ b ⊗ₘ K := by
    ext s hs
    unfold R
    rw [Kernel.compProd_apply hs,Measure.compProd_apply hs]
    rfl
  have he (b : β) : M b = (draw K (ρ b) n).prod (GaussianInputs.normal n w) := by
    simp only [M,G,Kernel.prod_apply,Kernel.const_apply,hr,draw]
  have hm := conditional_meas M ((clean_meas X).comp measurable_fst)
    (((target_meas X P hP).comp measurable_fst).add measurable_snd)
    measurable_fst.fst.fst
  simp_rw [conditionalInfo,he] at hm
  exact hm

end Kernel

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)

local notation "U" => 1-k.θ
local notation "K" => terminalPrior x k F s h (U)
local notation "ν" => terminalLaw x k F s h (U)
local notation "Z" => tagPosterior x k F s
local notation "L" => postKernel x k F s h

theorem side_meas (w : ℝ) : Measurable (sideInfo x k F s h w) := by
  have hp : Measurable (fun a : Tag x F => ((s a.1).post a.2).prob) :=
    measurable_from_prod_countable_left fun l =>
      (measurable_pi_apply l).comp h.measurable_post
  have hm := info_meas F.symbol Z L (K).fst hp w
  simp only [Kernel.fst_apply] at hm
  exact hm

theorem side_int {ξ w : ℝ} (hθ : 0 < k.θ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hx : v.g*v.r ≤ 1) (hw : 0 < w) :
    Integrable (fun y => 2*w*(sideInfo x k F s h w y).toReal) ν := by
  have h₁ := obs_int x k F s h one_pos
  have h₂ := obs_int x k F s h (show 0 < 1+ξ by positivity)
  have h₃ := (class_integral x k F s h).1
  refine (((h₁.sub h₂).add h₃).const_mul (predictK ξ)).mono'
    (measurable_const.mul (side_meas x k F s h w).ennreal_toReal).aestronglyMeasurable ?_
  filter_upwards [side_pointwise x k F s h hθ hξ hξ' hx hw] with y hy
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2*w*(sideInfo x k F s h w y).toReal)]
  exact hy

end Six.OutputError
