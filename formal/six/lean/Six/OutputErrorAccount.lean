import Six.OutputErrorOrdered
import Six.OutputErrorMoment
import Six.OutputErrorLaw

/-! # Charging the high pilot drop on the actual receiver space

Only the joint laws at the two ends of the interval are used. The
auxiliary observation may be reordered and the high coordinates may
use a different orthonormal basis. The pilot has already accumulated
the early variance θ before either endpoint is reached.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  Real PilotCharge OutputSecond Six.OutputError.Gaussian
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] {n m : ℕ}
    (x : Word n) (F : Design x)

local notation "I" => Fin F.dimK ⊕ Fin F.dimV

variable (q : Fin F.dimK → ℝ) (A : Finset (Fin F.dimK ⊕ Fin F.dimV)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → U} {X : Ω → Space m} {p t θ : ℝ}

local notation "V" => Space (Fintype.card A)
local notation "B" => Space (Fintype.card (Aᶜ : Finset I))
local notation "N" => GaussianInputs.normal

def realizes (L : Ω → U) (X : Ω → Space m) (t θ p : ℝ) : Prop :=
  ∃ (f : V ≃ᵐ Space m) (g : B ≃ᵐ U),
    (N (Fintype.card A) (p+t)).map f = N m (p+t) ∧
    (pilotLaw x F A t).map ((MeasurableEquiv.prodComm).trans (f.prodCongr g)) =
      HeatShift.observation μ X L (N m (t-θ))

variable [StandardBorelSpace U] [Nonempty U]

theorem realize_cost (hl : Measurable L) (hx : Measurable X) (hi : MemLp X 2 μ)
    (ht : θ < t) (hp : 0 < p+t) (h : realizes x F A μ L X t θ p) :
    pilotCost x F A p t = loss μ L X (p+θ) (t-θ) + m*log (2*π) := by
  obtain ⟨f,g,hf,hj⟩ := h
  let J := pilotLaw x F A t
  let e := (MeasurableEquiv.prodComm : B × V ≃ᵐ V × B).trans (f.prodCongr g)
  have he : J.map e = HeatShift.observation μ X L (N m (t-θ)) := hj
  have hh : J.fst.map g = μ.map L := by
    have hu := congrArg Measure.snd he
    rw [HeatShift.observation_snd μ hx hl,Measure.snd,Measure.map_map measurable_snd e.measurable] at hu
    rw [Measure.fst,Measure.map_map g.measurable measurable_fst]
    exact hu
  have hr : (J.fst.prod (N (Fintype.card A) (p+t))).map e =
      (N m (p+t)).prod (μ.map L) := by
    have hu := Measure.map_prod_map (N (Fintype.card A) (p+t)) J.fst f.measurable g.measurable
    rw [hf,hh] at hu
    erw [← Measure.map_map (f.prodCongr g).measurable measurable_swap,Measure.prod_swap]
    exact hu.symm
  have hb : (p+θ)+(t-θ) = p+t := by ring
  have hu := pilot_divergence μ hl hx hi (sub_pos.mpr ht) (show 0 < p+θ+(t-θ) by rwa [hb])
  unfold afterKL at hu
  rw [hb] at hu
  rw [pilotCost,LowDisintegrate.conditionalKL_eq,Channel.kl_rearrange _ _ e,he,hr]
  exact hu.2

theorem charged_drop (hl : Measurable L) (hx : Measurable X) (hi : MemLp X 2 μ)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ i ∈ A, terminalQ x F q i = p)
    (ha : ∀ i, Sum.inr i ∉ A) (hp' : 0 ≤ p) (hθ : 0 ≤ θ)
    (ht : θ < t) (ht' : t ≤ 1) (h : realizes x F A μ L X t θ p)
    (h' : realizes x F A μ L X 1 θ p) :
    loss μ L X (p+θ) (t-θ) - loss μ L X (p+θ) (1-θ) ≤
      FramePilotRef.atHeat x F q t - FramePilotRef.atHeat x F q 1 + 2*lateBonus x F t 1 := by
  have ht₀ := hθ.trans_lt ht
  have hu := pilot_cost_drop x F q A hq hp ha ht₀ ht'
  rw [realize_cost x F A μ hl hx hi ht (add_pos_of_nonneg_of_pos hp' ht₀) h,
    realize_cost x F A μ hl hx hi (ht.trans_le ht') (add_pos_of_nonneg_of_pos hp' one_pos) h',
    add_sub_add_right_eq_sub] at hu
  exact hu

end Six.OutputError.Pilot
