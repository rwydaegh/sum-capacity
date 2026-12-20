import Six.RealStopFlow
import Six.RealStopSlots
import Six.RealStopVolume
import Six.RealFlowCompare

/-! The displacement on a transport coupling vanishes on the kept
coordinates. Those coordinates have constant amplitude and variance,
so their law at the scaled stop equals their law at the start. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory HeatBlocks Comparison FrameLabel Filter
  Letters.Channel Real
open scoped Classical RealInnerProductSpace

variable {Ω Λ Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Ξ]
    {μ : Measure Ω} {η : Measure Λ} {ν : Measure Ξ}
    {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (k : Constants) (v : Reference) (b : Heats)
    (x : Word n) (β₀ S₀ : d.Index → ℝ)
    {X W : Λ → Space n} {U V : Ω → Space n}
    {p : Ξ → Ω × Space n} {q : Ξ → Λ × Space n} {D : Ξ → Space n}

local notation "row" => assigned d w i
local notation "σ" => axes d w i x v
local notation "e" => FrameLabel.direct d w i
local notation "S" => RealFlow.extend row S₀ (fun _ => 2 * b.d)
local notation "R" => rootMap e (factors row k v b)
local notation "M" => RealFlow.signal row e k v b β₀ X W b.ell
local notation "J" => readingLaw e S η (R ∘ M)
local notation "N" => RealFlow.signal row e k v b β₀ U V
local notation "T" => RealFlow.extend row S₀ (target k v b b.ell)
local notation "B" => RealFlow.extend row S₀ (variance k v b b.ell)
local notation "A" => RealFlow.extend row S₀ (variance k v b 1)
local notation "γ" => stdGaussian (Space n)

set_option maxHeartbeats 600000 in
theorem hold (hu : Measurable U) (hv : Measurable V) (hx : Measurable X) (hw : Measurable W)
    (hp : HasLaw p (μ.prod γ) ν) (hq : HasLaw q (η.prod γ) ν)
    (hobs : ∀ᵐ z ∂ν, RealFlow.output e B (N b.ell) (p z) = RealFlow.output e T M (q z) + D z)
    (hkeep : ∀ t, row t = none → ∀ᵐ z ∂ν, ⟪e t,D z⟫ = 0) :
    ((J).map σ).fst = ((readingLaw e A μ (N 1)).map σ).fst := by
  let F := Prod.fst ∘ σ
  have hf : Measurable F := measurable_fst.comp (σ).measurable
  have h₁ : Measurable (RealFlow.output e S (R ∘ M)) := by
    unfold RealFlow.output RealFlow.signal
    fun_prop
  have h₂ : Measurable (RealFlow.output e A (N 1)) := by
    unfold RealFlow.output RealFlow.signal
    fun_prop
  have he : (F ∘ RealFlow.output e S (R ∘ M)) ∘ q =ᵐ[ν]
      (F ∘ RealFlow.output e A (N 1)) ∘ p := by
    have hz : ∀ᵐ z ∂ν, ∀ t, row t = none → ⟪e t,D z⟫ = 0 :=
      eventually_all.mpr fun t => eventually_all.mpr fun ht => hkeep t ht
    filter_upwards [hobs,hz] with z h h'
    apply pilot_eq d w i x v
    intro t ht
    have hc := congrArg (fun y => ⟪e t,y⟫) h
    simp only [RealFlow.output,RealFlow.signal,Function.comp_apply,inner_add_right,
      rootMap,FineRotation.diag_inner,factors,RealFlow.extend,ht,h' t ht,
      sqrt_one,one_mul,add_zero] at hc ⊢
    exact hc.symm
  have h := Measure.map_congr (mβ := inferInstance) he
  rw [← (hf.comp h₁).aemeasurable.map_map_of_aemeasurable hq.aemeasurable,
    ← (hf.comp h₂).aemeasurable.map_map_of_aemeasurable hp.aemeasurable,
    hq.map_eq,hp.map_eq,← Measure.map_map hf h₁,← Measure.map_map hf h₂] at h
  rw [Measure.fst,Measure.fst,Measure.map_map measurable_fst (σ).measurable,
    Measure.map_map measurable_fst (σ).measurable]
  exact h

end Six.EntranceReal.Stop
