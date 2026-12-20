import Six.OutputErrorCanonical
import Six.OutputErrorObserved
import Six.OutputErrorExchange

/-! # The joint clean pilot and private reading

Recombine the independent pilot noises into the original vector.
The private reading is unchanged and the two forms of the side
observation determine each other.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real PilotCharge
  Comparison Six.OutputError.Gaussian
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (x : Word n) (k : Constants) (F : Design x) (s : Labels x k F)
    {v : Reference} {i j : Row} (h : PilotCharge.Record x k F s v i j)
    (S : Finset (Fin F.dimK))

local notation "U" => Space (Fintype.card (Sᶜ : Finset (Fin F.dimK)))
local notation "V" => Space (Fintype.card S)
local notation "A" => Space F.dimV
local notation "E" => Space F.dimK
local notation "e" => EuclideanSpace.basisFun (Fin F.dimK) ℝ
local notation "ρ" => SyncJoin.source x k F s h
local notation "P" => SyncJoin.pilot x k F
local notation "θ₀" => (1-k.θ)
local notation "G" => tagMean x k F s
local notation "Ω" => SyncJoin.Source x F
local notation "D" => (Ω × E) × A
local notation "γ" => stdGaussian A
local notation "η" => stdGaussian U
local notation "δ" => stdGaussian V
local notation "ν" => Measure.prod (trials x k F s h θ₀) γ
local notation "μ" => cleanLaw x k F s h S
local notation "M" => Measure.prod (Measure.prod ρ (stdGaussian E)) γ

def splitClean (z : D) : CleanState x F S × V :=
  (((separate e S z.1).1,z.2),(separate e S z.1).2)

theorem split_clean_law : MeasurePreserving (splitClean x F S) M ((μ).prod δ) := by
  let R := (ρ).prod η
  exact (measurePreserving_prodAssoc R γ δ).symm.comp
    (((MeasurePreserving.id R).prod Measure.measurePreserving_swap).comp
      ((measurePreserving_prodAssoc R δ γ).comp
        ((separate_law e S ρ).prod (MeasurePreserving.id γ))))

def castTrial (z : D) : Trial x F × A := (scaleSample θ₀ z.1,z.2)

theorem cast_trial_law : MeasurePreserving (castTrial x k F) M ν :=
  (scale_sample_law ρ θ₀).prod (MeasurePreserving.id γ)

def fullReading := paired (fun z => inverseDev θ₀ • cleanHigh x k F S z) (cleanSide x k F S)

def scaledMean (w : ℝ) (z : CleanState x F S) := inverseDev w • G (cleanTag x F S z)

theorem full_meas : Measurable (fullReading x k F S) :=
  ((((clean_high_meas x k F S).comp measurable_fst).const_smul (inverseDev θ₀)).add
    measurable_snd).prodMk ((clean_side_meas x k F S).comp measurable_fst)

include h in
theorem mean_meas (w : ℝ) : Measurable (scaledMean x k F s S w) :=
  ((tagMean_meas x k F s h).comp (clean_tag_meas x F S)).const_smul (inverseDev w)

theorem mean_lp (w : ℝ) : MemLp (scaledMean x k F s S w) 2 μ := by
  have hm := (tagMean_meas x k F s h).comp (clean_tag_meas x F S)
  have hi : MemLp (G ∘ cleanTag x F S) 2 μ :=
    MemLp.of_bound hm.aestronglyMeasurable ‖F.symbol‖
      (ae_of_all _ fun z => MeanDegrade.tagMean_bound x k F s (cleanTag x F S z))
  exact hi.const_smul (inverseDev w)

set_option maxHeartbeats 600000 in
theorem full_entropy (ht : k.θ < 1) (w : ℝ) :
    entropyGiven ((μ).prod δ) (fullReading x k F S) (scaledMean x k F s S w ∘ Prod.fst) =
      entropyGiven ν (privateReading x k F) (trialMean x k F s w) := by
  let u := splitClean x F S
  let v₀ := castTrial x k F
  let f (z : E × A) := ((normalizedPilot e S θ₀ z.1).1,(normalizedPilot e S θ₀ z.1).2,z.2)
  let g (z : V × U × A) := (unscalePilot e S θ₀ (z.1,z.2.1),z.2.2)
  have hu := split_clean_law x k F s h S
  have hv := cast_trial_law x k F s h
  have hf : Measurable f :=
    ((normalized_meas e S θ₀).comp measurable_fst).fst.prodMk
      (((normalized_meas e S θ₀).comp measurable_fst).snd.prodMk measurable_snd)
  have hg : Measurable g :=
    ((unscale_meas e S θ₀).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  have hz : fullReading x k F S ∘ u = f ∘ privateReading x k F ∘ v₀ := by
    funext z
    have hh := clean_eq e S P (sub_pos.mpr ht) z.1
    change _ = ((normalizedPilot e S θ₀ (combined P (scaleSample θ₀ z.1))).1,
      (normalizedPilot e S θ₀ (combined P (scaleSample θ₀ z.1))).2,F.symbol z.1.1.2.2 + z.2)
    rw [hh]
    rfl
  have hq : privateReading x k F ∘ v₀ = g ∘ fullReading x k F S ∘ u := by
    rw [hz]
    funext z
    exact Prod.ext (unscale_eq e S (sub_pos.mpr ht) _).symm rfl
  have hs : Measurable (trialMean x k F s w) :=
    (((tagMean_meas x k F s h).comp (retained_meas x F).fst).comp measurable_fst).const_smul
      (√w)⁻¹
  have hi := ((mean_lp x k F s h S w).comp_fst δ).comp_measurePreserving hu
  rw [← given_pull hu (full_meas x k F S) ((mean_meas x k F s h S w).comp measurable_fst),
    ← given_pull hv (private_meas x k F) hs]
  exact same_label ((full_meas x k F S).comp hu.measurable)
    ((private_meas x k F).comp hv.measurable)
    (((mean_meas x k F s h S w).comp measurable_fst).comp hu.measurable) hi hg hf hq hz

end Six.OutputError.Pilot
