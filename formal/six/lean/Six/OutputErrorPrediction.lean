import Six.OutputErrorOnAir
import Six.OutputErrorFrameScore

/-! # The prediction estimate on the transmitted message experiment -/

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

local notation "AA" => inputA x y a w r v
local notation "BB" => inputB x y a w r v k s t
local notation "MM" => meanB x y a w r v k s t
local notation "UU" => predictA x y a w r v
local notation "VV" => predictB x y a w r v k s t ξ
local notation "C" => (T ∘ p)


local notation "Z" => realNoise x y a w r v k s t
local notation "F₀" => onAir x y a w r v k s t ξ
local notation "R₀" => remainder x y a w r v k s t ξ

set_option maxHeartbeats 850000 in
theorem on_air {K : ℝ} {f : Frame}
    (hθ : 0 < k.θ) (hg : 0 < v.g) (hξ : 0 < ξ) (hK : 0 ≤ K) (hf : f.B = Frames.B a w)
    (hB : i.eB = ∫ y₀, partEnergy y k G s D y₀ ∂PilotCharge.law y k G)
    (hr : pilotRisk y k G s t S ξ ≤ meanRate ξ k.res K * (1+d v.g) * M v i j) :
    Measurable F₀ ∧ Measurable R₀ ∧ MemLp R₀ 2 μ ∧ MemLp (F₀ ∘ C) 2 μ ∧
      (∀ z, (O (p z)).2 = R₀ z + Z z + F₀ (C z)) ∧
      (∫ z, ‖R₀ z‖^2 ∂μ) ≤ pilotRate ξ k.res K * (1+d v.g) * (M v i j + f.B) := by
  have hh := predictA_lp x y a w r v k s t ξ hθ hg
  have ha := input_lp x y a w r v
  have hc := (data_meas y k G s t S R (d v.g) ξ).comp (lifted_law y k G s t S b).measurable
  have hn : ∀ l, ‖(coord e hh - coord e ha) l‖^2 ≤ 1+d v.g :=
    partner_energy x a w r v (X := V ∘ Y) («H» := H ∘ p) ha hh hg (sample_high y k G s t S R hθ hg)
  exact candidate_le a w (!r) e (v := v) (i := i) (j := j) (f := f)
    («A» := AA) (B := BB) («m» := MM) (U := UU) («V» := VV) («C» := C) («O» := fun z => (O (p z)).2)
    («Z» := Z) hg hξ k.res_nonneg hK hf hc (input_meas x y a w r v)
    (second_meas x y a w r v k s t) (predictA_meas x y a w r v)
    (predictB_meas x y a w r v k s t ξ)
    ha (second_lp x y a w r v k s t) (meanB_lp x y a w r v k s t)
    hh (predictB_lp x y a w r v k s t ξ) hn
    ((receiver_private x y a w r v k s t).trans hB.symm).le
    ((receiver_mean x y a w r v k s t ξ).trans hr) (received_word x y a w r v k s t)

end Six.OutputError.Pilot
