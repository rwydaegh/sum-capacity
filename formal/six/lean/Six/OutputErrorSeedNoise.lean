import Six.OutputErrorSeed
import Six.OutputSecondSample

/-! # The unobserved private Gaussian on the message coupling -/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real
  PilotCharge Comparison OutputSecond.Canonical
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n b : ℕ} (y : Word n) (k : Constants) (G : Design y) (s : Labels y k G)
    {v : Reference} {i j : Row} (h : PilotCharge.Record y k G s v i j)
    (S : Finset (Fin G.dimK)) (R : Space (Fintype.card S) ≃ₗᵢ[ℝ] Space b) (D ξ : ℝ)

local notation "A" => Space G.dimV
local notation "E" => Space G.dimK
local notation "U" => Space (Fintype.card (Sᶜ : Finset (Fin G.dimK)))
local notation "B" => Space b
local notation "γ" => stdGaussian B
local notation "Ω" => (y.I × E × unitInterval) × (U × A)
local notation "p" => lifted y k G s h S b
local notation "μ" => extendedLaw y G S b
local notation "T" => data y k G s S R D ξ
local notation "L" => label y G S b
local notation "I" => letter y G S b
local notation "Z" => privateNoise y G S b
local notation "Y" => message y G S b

theorem private_indep :
    IndepFun (Z ∘ p) (fun z => (((T (p z),L (p z)),I (p z)),Y z)) μ := by
  let F (z : Extended y G S b) := (((T (p z),L (p z)),I (p z)),Y z)
  let f (z : (Ω × B) × B) : Extended y G S b := (((z.1.1,0),z.1.2),z.2)
  have hf : Measurable f :=
    ((measurable_fst.fst.prodMk measurable_const).prodMk measurable_fst.snd).prodMk measurable_snd
  have hp := (lifted_law y k G s h S b).measurable
  have hm : Measurable F :=
    ((((data_meas y k G s h S R D ξ).prodMk (label_meas y G S b)).prodMk
      (OutputSecond.Canonical.letter_meas y G S b)).comp hp).prodMk (message_meas y G S b)
  have hi : IndepFun Prod.fst Prod.snd (seedLaw y G S) :=
    indepFun_prod (X := id) («Y» := id) measurable_id measurable_id
  have h₀ := OutputSecond.extend_indep (seedLaw y G S) γ measurable_fst measurable_snd hi
  have h₁ := OutputSecond.extend_indep ((seedLaw y G S).prod γ) γ
    (measurable_fst.fst.prodMk measurable_snd) measurable_fst.snd h₀
  exact (h₁.comp (hm.comp hf) measurable_id).symm

theorem seed_message :
    MeasurePreserving Y μ y.p.dist := by
  have hp : MeasurePreserving (seedCode y G S) (seedLaw y G S) y.p.dist :=
    measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_fst)
  exact hp.comp (measurePreserving_fst.comp measurePreserving_fst)

theorem true_part (z : Extended y G S b) : G.symbol (I (p z)) = G.part (y.X (Y z)) :=
  G.signal (Y z)

end Six.OutputError.Pilot
