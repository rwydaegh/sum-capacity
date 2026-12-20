import Six.CrossWeakChain
import Six.CrossWeakPrice
import Six.CrossWeakReceiver
import Six.DirectSimScales
import Six.HighFirst

/-! # The common weak reading completes the two trials at one receiver -/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison DirectSim
  FrameBridge FrameLabel FrameCov WeakTransport WeakNoise TerminalRows CostLow
open scoped Classical

variable {l m p : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → Space l} {X Y : Ω → Space m} {U : Ω → Space p}
    {P : Measure ((Space l × Space m) × Space p)} {H : ℝ}

theorem corrected (hz : Measurable Z) (hx : Measurable X) (hy : Measurable Y) (hu : Measurable U)
    (hs : μ.map (fun ω => ((Z ω,X ω),U ω)) = P)
    (hc : Integrable (fun ω => ‖Y ω-X ω‖^2) μ) (he : (∫ ω, ‖Y ω-X ω‖^2 ∂μ) ≤ H) :
    Move (μ.map (fun ω => (Z ω,Y ω))) P.fst H := by
  have hh := congrArg Measure.fst hs
  rw [Measure.fst_map_prodMk (hz.prodMk hx) hu] at hh
  refine Move.intro μ (fun ω => (Z ω,Y ω)) (fun ω => (Z ω,X ω))
    ((hz.prodMk hy).measurePreserving μ) ⟨hz.prodMk hx,hh⟩ ?_ hc ?_
  · simp
  · simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),integral_zero,zero_add] using he

private theorem same_observation {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {L : Ξ → Space l × Space m} (hz : Measurable Z) (hy : Measurable Y)
    (hl : MeasurePreserving L ρ (μ.map (fun ω => (Z ω,Y ω)))) (s : ℝ) :
    observation μ Z Y s = observation ρ (Prod.fst ∘ L) (Prod.snd ∘ L) s := by
  let f := fun z : (Space l × Space m) × Space m => (z.1.1,z.1.2 + z.2)
  have hf : Measurable f := measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
  have h₁ := ((hz.prodMk hy).measurePreserving μ).prod (MeasurePreserving.id (normal m s))
  have h₂ := hl.prod (MeasurePreserving.id (normal m s))
  exact (((hf.measurePreserving _).comp h₁).map_eq).trans
    (((hf.measurePreserving _).comp h₂).map_eq).symm

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference) (b : Heats)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a : ℝ) (i z : Row) {δ K u : ℝ}

local notation "w" => width k v.g
local notation "A" => weak d w j
local notation "T" => parts d w (!j)
local notation "f" => common x y k v d
local notation "e" => own x y j
local notation "s" => (b.d/2)
local notation "V" => WeakNoise.variance k v b
local notation "R" => supplement d w j k v b
local notation "G" => processHigh d w j k v b
local notation "J" => target d w j e v k b (dA k v b) (dE v b) s
local notation "O" => observedLow e d w j v (b.D+4) 1

set_option maxHeartbeats 600000 in
theorem trials_of_move (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    {τ : Measure (Space (Fintype.card A) × Space (Fintype.card T))}
    (h : HighShared.First d w j e v k b f i z K τ)
    (hc : Move (WeakNoise.read (received x y k v d j a) R G (extra v V))
      (J).fst (crossCost k v b f i z K))
    (hK : 0 ≤ K) (hfit : K+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low)
    (hweak : 2*(1+k.ε⁻¹)*(1+(b.D+19)/s)*price b K ≤ k.weak)
    (hT : 0 ≤ z.T) (hmin : i.T = minimum τ (v.t+V))
    (hel : i.EL = v.g*(1+v.p)*allowance v k f i z) :
    Trials x y k v d j a b f i z u O := by
  cases h with
  | @intro Ω _ μ _ Z X Y U hz hx hy hu hi hd hs he hcost =>
    have hm := corrected hz hx hy hu hs hd hcost
    have hh := ((hc.trans hm.symm).mono (price_bound k v b f i z K hv.hg.le hT hK)).symm
    rw [canonical_simulate v k b d w j e hv hg] at hs
    rw [← he] at hmin
    cases hh with
    | @intro Ξ _ ρ _ L P hl hp h₁ h₂ h₃ =>
      have ho : observation μ Z Y s = observation ρ (Prod.fst ∘ L) (Prod.snd ∘ L) s := by
        exact same_observation hz hy hl s
      exact Trials.intro R (fresh d w j v k b (dA k v b) (dE v b) s)
        hz hx hy hu (process_meas d w j e v (dA k v b) (dE v b)) hi hd hs hK hfit hcost
        G (processHigh_meas d w j k v b) hl.measurable.fst hp.measurable.fst
        hl.measurable.snd hp.measurable.snd ho hp.map_eq h₁ h₂ h₃
        (price_nonneg b K hK) hweak hmin hel

end Six.CrossWeak
