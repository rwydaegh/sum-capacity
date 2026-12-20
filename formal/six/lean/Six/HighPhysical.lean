import Six.HighTripleEnd
import Six.HighTrialLaw
import Six.HighTransfer
import Six.DirectSimOriginalLow

/-! # The low coupling on the original experiment -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared CrossWeak
  TerminalRows
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "e" => T.disclosure.experiment

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
    {R : T.disclosure.experiment.Ω → unitInterval} {δ : ℝ}

local notation "a" => dA k v b
local notation "c" => dE v b
local notation "s" => (b.d/2)
local notation "C" => HighShared.price k b h.W

set_option maxHeartbeats 800000 in
theorem physical_join (f : Frame) (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    (hb : i.eB = T.disclosure.residualPower (highAxis d w (!j)))
    (hf : f.B = Frames.B d w)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hp : T.knownPilot ξ)
    (horig : T.originalLawLow ξ a c b = T.finalTriple h ξ b)
    {u : ℝ} (hbudget : Budget v k b f i z u (observedLow x d w j v (b.D+4) 1))
    (hfit : C+(b.D-1)/(1-(k.θ+u))+(1+v.g*v.r)*k.res ≤ k.low)
    (V : ℝ) :
    Nonempty (CostLow.Joined (T.originalBase b) (T.originalX ξ a c) (T.originalU ξ)
      V (1+v.p) (allowance v k f i z)) := by
  have hn : MeasurePreserving ξ (e).law (stdGaussian (Space n)) := by
    have hu : MeasurePreserving Prod.snd
        (x.p.dist.prod ((stdGaussian (Space n)).prod (volume : Measure unitInterval)))
        ((stdGaussian (Space n)).prod (volume : Measure unitInterval)) :=
      ⟨measurable_snd,Measure.snd_prod⟩
    have hr : MeasurePreserving Prod.fst
        ((stdGaussian (Space n)).prod (volume : Measure unitInterval)) (stdGaussian (Space n)) :=
      ⟨measurable_fst,Measure.fst_prod⟩
    exact hr.comp (hu.comp hz)
  obtain ⟨L,K,hl,he,hK,hμ,hjoint,hi,hcost⟩ := T.coupled_residual h f hv.hg hb hf hn
  obtain ⟨hw,hx,hy,hu,_⟩ := T.trial_meas ξ b L he hp hl hn.measurable
  have ho := T.triple_read h ξ b hv hg L he hp hl hn.measurable hjoint
  have ht := T.trial_target h ξ b hv hg hz hμ
  obtain ⟨hd,hb'⟩ := T.trial_cost h ξ b f hv hx hy hi hcost
  have hi' := target_integrable hw hx hu ht (weak_moment d w j x v k b a c s)
  have he' := ht.trans (canonical_simulate v k b d w j x hv hg)
  exact Budget.transfer _ _ hbudget hw hx hy hu (process_meas d w j x v a c)
    hi' hd he' (HighShared.half_pos b) (HighShared.price_nonneg k b h.W h.W_large)
    hfit hb' (T.originalX_meas ξ a c hn.measurable) (T.originalU_meas ξ hn.measurable)
    (horig.trans ho.symm) V

end Six.FrameClean.Table
