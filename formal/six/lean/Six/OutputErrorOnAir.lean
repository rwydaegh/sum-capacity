import Six.OutputErrorSampleCost
import Six.OutputAxesObserved

/-! # The predictor on the physical interference sample

The received low-precision pilot estimates the primed coordinates.
The noisy class mean and this pilot predict the remaining private
mean. Rotating both predictions gives a function of the disclosed
variables on the receiver's original active coordinates.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real
  PilotCharge Comparison Frames FrameLabel OutputSecond OutputSecond.Canonical
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Classical

variable {n : ℕ} (x y : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (a : Planes.Decomposition P Q) (w : ℝ) (r : Bool) (v : Reference) (k : Constants)
    (s : Labels y k (design a w r y v))
    {i j : Row} (t : PilotCharge.Record y k (design a w r y v) s v i j)

local notation "G" => design a w r y v
local notation "S" => activeSet y a w r v
local notation "b" => MeanDegrade.count a w r
local notation "m" => dimA x a w (!r) v
local notation "R" => primeArrange y a w r v
local notation "e" => activeBasis x a w (!r) v
local notation "A" => activePart x a w r v
local notation "J" => activePartner x a w r v
local notation "Ω" => Extended y G S b
local notation "μ" => extendedLaw y G S b
local notation "p" => lifted y k G s t S b
local notation "I" => letter y G S b
local notation "L" => label y G S b
local notation "Y" => message y G S b
local notation "H" => high y k G S R (d v.g)
local notation "O" => observed x y a w r v k
local notation "M₀" => tagMean y k G s
local notation "V" => primeValue y G S R
local notation "D" => (FrameCleanRef.shared a w r)ᶜ

variable (ξ : ℝ)
local notation "T" => data y k G s S R (d v.g) ξ
local notation "P₀" => receiver y k G s t S R ξ
local notation "W" => Side y G S b

def inputA (z : Ω) := J (V (Y z))
def inputB (z : Ω) := A ((G).symbol (I (p z)))
def meanB (z : Ω) := A (M₀ (L (p z)))
def predictA (z : W) := J z.2.1
def predictB (z : W) := A (P₀ z)

local notation "AA" => inputA x y a w r v
local notation "BB" => inputB x y a w r v k s t
local notation "MM" => meanB x y a w r v k s t
local notation "UU" => predictA x y a w r v
local notation "VV" => predictB x y a w r v k s t ξ
local notation "C" => (T ∘ p)

def onAir := candidateMap a w (!r) e UU VV
def remainder := candidateResidual a w (!r) e AA BB UU VV C
def realNoise (z : Ω) := (O (p z)).2 - (channels x a w r v (y.X (Y z))).2

theorem input_meas : Measurable AA :=
  (measurable_of_finite (fun z => J (V z))).comp (message_meas y G S b)

theorem input_lp : MemLp AA 2 μ := by
  let f (z) := J (V z)
  exact MemLp.of_bound (input_meas x y a w r v).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun z => norm_le_pi_norm f (Y z))

theorem second_meas : Measurable BB :=
  (measurable_of_finite (fun z => A ((G).symbol z))).comp
    ((OutputSecond.Canonical.letter_meas y G S b).comp (lifted_law y k G s t S b).measurable)

theorem second_lp : MemLp BB 2 μ := by
  let f (z) := A ((G).symbol z)
  exact MemLp.of_bound (second_meas x y a w r v k s t).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun z => norm_le_pi_norm f (I (p z)))

theorem meanB_lp : MemLp MM 2 μ := by
  have hm := (tagMean_meas y k G s t).comp
    ((label_meas y G S b).comp (lifted_law y k G s t S b).measurable)
  have hi : MemLp (M₀ ∘ L ∘ p) 2 μ :=
    MemLp.of_bound hm.aestronglyMeasurable ‖(G).symbol‖
      (ae_of_all _ fun z => MeanDegrade.tagMean_bound y k G s (L (p z)))
  exact hi.continuousLinearMap_comp (A).toContinuousLinearMap

theorem predictA_meas : Measurable UU :=
  (J).continuous_of_finiteDimensional.measurable.comp measurable_snd.fst

theorem predictB_meas : Measurable VV :=
  (A).continuous_of_finiteDimensional.measurable.comp (receiver_meas y k G s t S R ξ)

theorem predictA_lp (hθ : 0 < k.θ) (hg : 0 < v.g) : MemLp (UU ∘ C) 2 μ :=
  (sample_high_lp y k G s t S R hθ hg).continuousLinearMap_comp (J).toContinuousLinearMap

theorem predictB_lp : MemLp (VV ∘ C) 2 μ :=
  ((receiver_lp y k G s t S R ξ).comp_measurePreserving
    (lifted_law y k G s t S b)).continuousLinearMap_comp (A).toContinuousLinearMap

theorem receiver_private :
    (∫ z, ‖BB z-MM z‖^2 ∂μ) = ∫ z, partEnergy y k G s D z ∂PilotCharge.law y k G := by
  let f (z) := ‖A (errorLetter y k G s z)‖^2
  have hm : Measurable f :=
    (((A).continuous_of_finiteDimensional.measurable.comp
      (Pilot.letter_meas y k G s t)).norm.pow_const 2)
  have he := (sample_letter y k G s t S b).hasLaw.integral_comp hm.aestronglyMeasurable
  refine Eq.trans ?_ (he.trans (private_cost x y a w r v k s t))
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply,f,errorLetter,inputB,meanB]
  erw [map_sub]

theorem receiver_mean :
    (∫ z, ‖MM z - VV (C z)‖^2 ∂μ) ≤ pilotRisk y k G s t S ξ := by
  have hu := (receiver_lp y k G s t S R ξ).comp_measurePreserving (lifted_law y k G s t S b)
  have hm := (tagMean_meas y k G s t).comp
    ((label_meas y G S b).comp (lifted_law y k G s t S b).measurable)
  have hi : MemLp (M₀ ∘ L ∘ p) 2 μ :=
    MemLp.of_bound hm.aestronglyMeasurable ‖(G).symbol‖
      (ae_of_all _ fun z => MeanDegrade.tagMean_bound y k G s (L (p z)))
  refine le_trans ?_ (sample_risk y k G s t S R ξ).le
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hi.sub hu).norm.integrable_sq (ae_of_all _ fun z => ?_)
  change ‖A (M₀ (L (p z))) - A (P₀ (T (p z)))‖^2 ≤ _
  erw [← map_sub]
  exact private_norm x a w r v _

theorem received_word (z : Ω) :
    (O (p z)).2 = rotateWord a w (!r) e (AA z) (BB z) + realNoise x y a w r v k s t z := by
  have he : (channels x a w r v (y.X (Y z))).2 =
      rotateWord a w (!r) e (AA z) (BB z) := by
    unfold inputB
    rw [true_part y k G s t S]
    exact active_rotation x y a w r v (y.X (Y z))
  rw [realNoise,he,add_sub_cancel]

end Six.OutputError.Pilot
