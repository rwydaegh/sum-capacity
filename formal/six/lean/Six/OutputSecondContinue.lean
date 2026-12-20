import Six.OutputSecondAxes
import Six.OutputSecondPilot

/-! Continuation of the centered A output in the direct pilot
coordinates of the physical word. The law of the retained pilot is
specified by the sender index and an independent low noise. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs PilotCharge FrameLabel FramePilotRef Comparison Real Finset
  Frames FrameCov FrameClean TerminalRows PhasePrice MeasureTheory InformationTheory HeatShift
  ProbabilityTheory
open scoped Classical RealInnerProductSpace ENNReal

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)
    {k : Constants} {δ θ a : ℝ}

local notation "F" => design d w j x v
local notation "e" => EuclideanSpace.basisFun (Fin (PilotCharge.Design.dimK F)) ℝ
local notation "S" => activeSet x d w j v
def dimA := Fintype.card S
def dimL := Fintype.card ((S)ᶜ : Finset (Fin (F).dimK))

def lowSignal (i : x.I) := FrameLabel.project e (S)ᶜ (unitCenters x F i)


/-- A coordinate description of the direct pilot. Both the marginal
energy and the joint loss refer to the unmodified finite word. -/
structure PilotView (l m : ℕ) where
  lo : x.I → Space l
  act : x.I → Space m
  joint : ℝ → Measure (Space l × Space m)
  prob : ∀ t, IsProbabilityMeasure (joint t)
  law : ∀ t, (x.p.dist.prod ((GaussianInputs.normal l t).prod (GaussianInputs.normal m t))).map
    (fun z => (lo z.1 + z.2.1,act z.1 + z.2.2)) = joint t
  kl : ∀ {δ θ}, Valid v δ → 0 < θ →
    klDiv (joint θ) ((GaussianInputs.normal l (v.p+θ)).prod
      (GaussianInputs.normal m (P0 v.g v.s+θ))) =
      ENNReal.ofReal (FramePilotRef.loss x d w j v θ/2)
  size : m = Frames.count d w (!j) j
  mean : (∫ i, act i ∂x.p.dist) = 0
  energy : (∫ i, ‖act i‖^2 ∂x.p.dist) = measuredPower x d w j (!j) j

def view : PilotView x d w j v (dimL x d w j v) (dimA x d w j v) where
  lo := lowSignal x d w j v
  act := OutputSecond.signal x d w j v
  joint := jointPilot x d w j v
  prob t := by unfold dimL dimA; infer_instance
  law t := (LowConditional.two_heats e x.p (unitCenters x F) S (fun _ => t)
    (u := t) (t := t) (fun _ _ => rfl) (fun _ _ => rfl)).symm
  kl := joint_pilot_kl x d w j v
  size := active_size x d w j v
  mean := signal_mean x d w j v
  energy := signal_energy x d w j v

variable {l m : ℕ} (b : PilotView x d w j v l m)
variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] [StandardBorelSpace U]
    [Nonempty U] {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Ω → x.I}
    {N : Ω → Space l} {Y : Ω → U} {R Z G : Ω → Space m}

local notation "X" => (b.act ∘ I)
local notation "L" => (fun ω => b.lo (I ω) + N ω)
local notation "V" => (fun ω => (L ω,Y ω))

def Draw {r : ℕ} (μ : Measure Ω) (I : Ω → x.I) (N₀ : Ω → Space r) (θ : ℝ) :=
  MeasurePreserving (fun ω => (I ω,N₀ ω)) μ (x.p.dist.prod (GaussianInputs.normal r θ))

omit [IsProbabilityMeasure μ] in
theorem Draw.facts {r : ℕ} {N₀ : Ω → Space r}
    (h : Draw x μ I N₀ θ) : MeasurePreserving I μ x.p.dist ∧ Measurable N₀ := by
  unfold Draw at h
  exact ⟨measurePreserving_fst.comp h,h.measurable.snd⟩

set_option maxHeartbeats 65000 in
private theorem fresh_law {r s : ℕ} (X₀ : x.I → Space s) (L₀ : x.I → Space r)
    {N₀ : Ω → Space r}
    (h : MeasurePreserving (fun ω => (I ω,N₀ ω)) μ (x.p.dist.prod (GaussianInputs.normal r θ))) :
    (HeatShift.observation μ (X₀ ∘ I) (fun ω => L₀ (I ω) + N₀ ω) (GaussianInputs.normal s θ)).map Prod.swap =
      (x.p.dist.prod ((GaussianInputs.normal r θ).prod (GaussianInputs.normal s θ))).map
        (fun z => (L₀ z.1 + z.2.1,X₀ z.1 + z.2.2)) := by
  have hm : Measurable (X₀ ∘ I) := (measurable_of_finite X₀).comp h.measurable.fst
  have hl : Measurable (fun ω => L₀ (I ω) + N₀ ω) :=
    ((measurable_of_finite L₀).comp h.measurable.fst).add h.measurable.snd
  have hp := (measurePreserving_prodAssoc x.p.dist (GaussianInputs.normal r θ) (GaussianInputs.normal s θ)).comp
    (h.prod (MeasurePreserving.id (GaussianInputs.normal s θ)))
  have hf : Measurable (fun z : x.I × Space r × Space s =>
      (L₀ z.1 + z.2.1,X₀ z.1 + z.2.2)) :=
    (((measurable_of_finite L₀).comp measurable_fst).add measurable_snd.fst).prodMk
      (((measurable_of_finite X₀).comp measurable_fst).add measurable_snd.snd)
  have hg : Measurable (fun z : Ω × Space s => ((X₀ ∘ I) z.1 + z.2,L₀ (I z.1) + N₀ z.1)) :=
    ((hm.comp measurable_fst).add measurable_snd).prodMk (hl.comp measurable_fst)
  rw [← hp.map_eq,Measure.map_map hf hp.measurable,HeatShift.observation,
    Measure.map_map measurable_swap hg]
  rfl

set_option maxHeartbeats 65000 in
theorem fresh_pilot (h : Draw x μ I N θ) :
    (HeatShift.observation μ X L (GaussianInputs.normal m θ)).map Prod.swap = b.joint θ := by
  exact (fresh_law (I := I) (N₀ := N) (θ := θ) (μ := μ) x b.act b.lo h).trans (b.law θ)

private theorem split_real {A B I : ℝ≥0∞} {D : ℝ} (hd : 0 ≤ D)
    (ha : A ≠ ∞) (hb : B ≠ ∞) (h : A + B = ENNReal.ofReal (D/2) + I) :
    I ≠ ∞ ∧ 2*A.toReal + 2*B.toReal = D + 2*I.toReal := by
  have hf : ENNReal.ofReal (D/2) + I ≠ ∞ := by
    rw [← h]
    exact ENNReal.add_ne_top.mpr ⟨ha,hb⟩
  have hi := (ENNReal.add_ne_top.mp hf).2
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_add ENNReal.ofReal_ne_top hi,
    ENNReal.toReal_ofReal (by positivity)] at he
  exact ⟨hi,by linarith only [he]⟩

def lowLoss (θ : ℝ) := klDiv (b.joint θ).fst (GaussianInputs.normal l (v.p+θ))

set_option maxHeartbeats 90000 in
theorem continue_direct (hv : Valid v δ) (ha : a^2 = v.g) (ht : v.g < k.θ)
    (h : Draw x μ I N k.θ)
    (hr : Measurable R) (hy : Measurable Y) (hr' : MemLp R 2 μ)
    (hz : MeasurePreserving Z μ (stdGaussian (Space m)))
    (hu : MeasurePreserving G μ (stdGaussian (Space m)))
    (hi : IndepFun X (fun ω => R ω + Z ω) μ)
    (hj : IndepFun R G μ)
    (hk : IndepFun (fun ω => (X ω,V ω)) G μ)
    (hf : conditionalKL μ (receivedA X R Z a) V (P0 v.g v.s+v.g) ≠ ∞) :
    keptInfo μ k.θ L X Y ≠ ∞ ∧
    conditionalH μ (receivedA X R Z a) V (P0 v.g v.s+v.g) -
      2 * (lowLoss x d w j v b k.θ).toReal ≤
      directRef x d w j v - FramePilotRef.loss x d w j v k.θ -
        2 * (keptInfo μ k.θ L X Y).toReal + OutputError.direct k v (risk μ R Z G) := by
  obtain ⟨hm,hN⟩ := Draw.facts x h
  have hx : Measurable X := (measurable_of_finite (b.act)).comp hm.measurable
  have hl : Measurable L := ((measurable_of_finite (b.lo)).comp hm.measurable).add
    hN
  have hx' : MemLp X 2 μ := (show MemLp (b.act) 2 x.p.dist by
    rw [memLp_two_iff_integrable_sq_norm (measurable_of_finite (b.act)).aestronglyMeasurable]
    exact Integrable.of_finite).comp_measurePreserving hm
  have hx₀ : (∫ ω, X ω ∂μ) = 0 :=
    (hm.hasLaw.integral_comp (measurable_of_finite (b.act)).aestronglyMeasurable).trans
      (b.mean)
  have hx₂ : (∫ ω, ‖X ω‖^2 ∂μ) = measuredPower x d w j (!j) j :=
    (hm.hasLaw.integral_comp (measurable_of_finite
      (fun i => ‖b.act i‖^2)).aestronglyMeasurable).trans (b.energy)
  have hp : 0 < P0 v.g v.s + v.g := add_pos (zero_lt_one.trans_le (OutputError.first_power hv)) hv.hg
  obtain ⟨ha',hd⟩ := direct_entropy (μ := μ) (R := R) (G := G) (Z := Z) hx hr (hl.prodMk hy) ha ht hp hx' hr' hz hu hx₀ hi hj hk hf
  have he := after_chain μ (P0 v.g v.s) k.θ (GaussianInputs.normal l (v.p+k.θ)) hl hx hy
  have hθ := hv.hg.trans ht
  have hm' : (b.joint k.θ).fst = μ.map L := by
    rw [← fresh_pilot (I := I) (N := N) x d w j v b h,Measure.fst_map_swap,observation_snd μ hx hl]
  have hk' := b.kl hv hθ
  let := b.prob k.θ
  have hf' := (LowDisintegrate.finite _ _ _ (hk'.trans_ne ENNReal.ofReal_ne_top)).1
  rw [fresh_pilot (I := I) (N := N) x d w j v b h, hk', ← hm'] at he
  obtain ⟨hI,hbal⟩ := split_real (pilot_loss_nonneg x d w j v hv hθ) hf' ha' he
  refine ⟨hI, ?_⟩
  have hsize : (m : ℝ) = (Frames.count d w (!j) j : ℝ) := by
    exact congrArg Nat.cast (b.size)
  rw [hx₂] at hd
  rw [hsize] at hd
  unfold directRef activeExcess OutputError.direct lowLoss
  linarith only [hd,hbal]

end Six.OutputSecond
