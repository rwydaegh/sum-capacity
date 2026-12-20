import Six.OutputErrorSideInfo

/-! # The actual extra information after the unit pilot -/

noncomputable section
namespace Six.OutputError

open Letters Letters.Entropy Letters.Channel MeasureTheory ProbabilityTheory Label
  FineInformation PilotCharge Real Finset HeatShift InformationTheory Comparison
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

theorem barycenter {ι α : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace α] (μ : Measure (α × ι)) [IsProbabilityMeasure μ]
    (P : α → Law ι) (K : Kernel α ι) [IsMarkovKernel K] (p : Law ι)
    (hK : ∀ a, K a = (P a).dist) (hfactor : μ = μ.fst ⊗ₘ K) (hs : μ.snd = p.dist)
    (i : ι) : ∫ a, (P a).prob i ∂μ.fst = p.prob i := by
  classical
  let G (j : ι) := if j = i then (1:ℝ) else 0
  have hg (q : Law ι) : (∫ j, G j ∂q.dist) = q.prob i := by
    rw [Law.integral_dist]
    simp [G]
  have hi : Integrable (G ∘ Prod.snd) μ := Integrable.of_finite.comp_measurable measurable_snd
  have he : (∫ z, (G ∘ Prod.snd) z ∂μ) = p.prob i := by
    simp only [Function.comp_apply]
    rw [← integral_map measurable_snd.aemeasurable (measurable_of_finite G).aestronglyMeasurable,
      ← Measure.snd,hs,hg]
  rw [hfactor] at hi he
  rw [Measure.integral_compProd hi] at he
  simp only [Function.comp_apply,hK,hg] at he
  exact he

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)

local notation "U" => 1-k.θ
local notation "K" => terminalPrior x k F s h (U)
local notation "ν" => terminalLaw x k F s h (U)
def tagPosterior (a : Tag x F) := (s a.1).post a.2

local notation "Z" => tagPosterior x k F s
local notation "L" => postKernel x k F s h

def sideInfo (w : ℝ) (y : Space F.dimK) :=
  extraInfo F.symbol Z L ((K) y).fst w

def obs (t : ℝ) (y : Space F.dimK) :=
  FineBlock.observed (heatedTrial x k F s h (U) t y) (tagMean x k F s)

def classAvg (y : Space F.dimK) :=
  ∫ a : Tag x F, classD x F 1 ((s a.1).post a.2).prob ∂((K) y).fst

theorem side_pointwise {ξ w : ℝ} (hθ : 0 < k.θ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hx : v.g*v.r ≤ 1) (hw : 0 < w) :
    ∀ᵐ y ∂ν, 2*w*(sideInfo x k F s h w y).toReal ≤
      predictK ξ * (obs x k F s h 1 y - obs x k F s h (1+ξ) y + classAvg x k F s h y) := by
  have hp : Measurable (fun a : Tag x F => ((s a.1).post a.2).prob) :=
    measurable_from_prod_countable_left fun l =>
      (measurable_pi_apply l).comp h.measurable_post
  filter_upwards [terminal_factor x k F s h (U),
    terminal_snd x k F s h hθ (sub_nonneg.mpr k.θ_le)] with y hf hs
  let q := midPrior x F (k.θ+(U)) ((√(k.θ+(U)))⁻¹ • y)
  have he (t : ℝ) (ht : 0 < t) :
      obs x k F s h t y = observedInfo x F q ((K) y).fst Z t :=
    observed_eq x k F s h (U) y q ht hf hs
  rw [he 1 one_pos, he (1+ξ) (by positivity)]
  exact fiber_cost ((K) y).fst x F q Z L hξ hξ' hw (variance_nonneg x k F s h)
    (fun l => (variance_upper x k F s h l).trans hx) hp (postKernel_eq x k F s h)
    (barycenter ((K) y) Z L q (postKernel_eq x k F s h) hf hs)

theorem obs_int {t : ℝ} (ht : 0 < t) : Integrable (obs x k F s h t) ν := by
  have hm := tagMean_meas x k F s h
  have ha := FineBlock.measurable_restored (heatedTrial x k F s h (U) t) hm
  have hf := FineBlock.source_finite F.symbol K hm ht ν
  exact (integrable_toReal_of_lintegral_ne_top ha.aemeasurable hf).const_mul 2

theorem class_integral : Integrable (classAvg x k F s h) ν ∧
    (∫ y, classAvg x k F s h y ∂ν) = ∫ y, deviation x k F s 1 y ∂law x k F := by
  obtain ⟨hi,he⟩ := terminal_tag_average x k F s h (U) (classD_cont x F 1)
  refine ⟨hi,he.trans ?_⟩
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact sum_congr rfl fun a _ =>
    congrArg ((s y).weight.prob a * ·) (classD_eq x k F s 1 y a).symm

theorem side_total {ξ w : ℝ} (hθ : 0 < k.θ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hx : v.g*v.r ≤ 1) (hw : 0 < w)
    (hJ : i.J = bU x k F s 1 - bU x k F s (1+ξ))
    (hD : i.D₁ = ∫ y, deviation x k F s 1 y ∂law x k F) :
    (∫ y, 2*w*(sideInfo x k F s h w y).toReal ∂ν) ≤ predictK ξ * (i.J+i.D₁) := by
  have h₁ := obs_int x k F s h one_pos
  have h₂ := obs_int x k F s h (show 0 < 1+ξ by positivity)
  obtain ⟨h₃,he⟩ := class_integral x k F s h
  have hi : Integrable (fun y => obs x k F s h 1 y - obs x k F s h (1+ξ) y) ν := h₁.sub h₂
  have hm := integral_mono_of_nonneg
    (ae_of_all _ fun y => mul_nonneg (by positivity : 0 ≤ 2*w)
      (ENNReal.toReal_nonneg (a := sideInfo x k F s h w y)))
    ((hi.fun_add h₃).const_mul (predictK ξ)) (side_pointwise x k F s h hθ hξ hξ' hx hw)
  rw [integral_const_mul (predictK ξ),integral_add hi h₃,integral_sub h₁ h₂,he] at hm
  rw [hJ,hD,← trialInfo_one x k F s h hθ one_pos,
    ← trialInfo_one x k F s h hθ (show 0 < 1+ξ by positivity)]
  exact hm

end Six.OutputError
