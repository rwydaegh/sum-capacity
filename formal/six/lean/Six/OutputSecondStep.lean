import Six.OutputSecondContinue
import Six.OutputSecondDisclose

/-! Continuation to the full pilot after disclosing the interfering
readings. Only the conditional entropy of the B and E readings is
left to compare. The cost of conditioning on the active part of the
pilot is paid by the information retained in the A divergence. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs PilotCharge FrameLabel FramePilotRef Comparison Real Finset
  Frames FrameCov FrameClean TerminalRows PhasePrice MeasureTheory InformationTheory HeatShift
  ProbabilityTheory
open scoped Classical RealInnerProductSpace ENNReal

variable {n l m r : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)
    (b : PilotView x d w j v l m)
    {k : Constants} {δ θ a : ℝ} {Ω U : Type}
    [MeasurableSpace Ω] [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Ω → x.I} {N : Ω → Space l} {Y : Ω → U} {R Z G : Ω → Space m}

local notation "X" => (b.act ∘ I)
local notation "L" => (fun ω => b.lo (I ω) + N ω)

theorem low_marginal (h : Draw x μ I N θ) :
    lowLoss x d w j v b θ = klDiv (μ.map L) (GaussianInputs.normal l (v.p+θ)) := by
  obtain ⟨hm,hN⟩ := Draw.facts x h
  have hx : Measurable X := (measurable_of_finite b.act).comp hm.measurable
  have hl : Measurable L := ((measurable_of_finite b.lo).comp hm.measurable).add hN
  rw [lowLoss, ← fresh_pilot (I := I) (N := N) x d w j v b h,
    Measure.fst_map_swap,observation_snd μ hx hl]

theorem after_finite (hv : Valid v δ) (ht : 0 < θ) (h : Draw x μ I N θ)
    (hy : Measurable Y) (hf : keptInfo μ θ L X Y ≠ ∞) :
    afterKL μ X (fun ω => (L ω,Y ω)) (P0 v.g v.s) θ ≠ ∞ := by
  obtain ⟨hm,hN⟩ := Draw.facts x h
  have hx : Measurable X := (measurable_of_finite b.act).comp hm.measurable
  have hl : Measurable L := ((measurable_of_finite b.lo).comp hm.measurable).add hN
  have he := after_chain μ (P0 v.g v.s) θ (GaussianInputs.normal l (v.p+θ)) hl hx hy
  rw [fresh_pilot (I := I) (N := N) x d w j v b h, b.kl hv ht] at he
  exact (ENNReal.add_ne_top.mp (he.trans_ne
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hf⟩))).2

variable {A : Ω → Space m} {B : Ω → Space r} {C : Ω → U}
    {D : Space l × U × Space r → Space m}

local notation "S" => (fun ω => (L ω,C ω,B ω))
local notation "J" => (fun ω => (B ω,A ω))
local notation "K" => (fun ω => (C ω,B ω))

theorem direct_step (hv : Valid v δ) (ha : a^2 = v.g) (ht : v.g < k.θ)
    (h : Draw x μ I N k.θ)
    (hr : Measurable R) (hr' : MemLp R 2 μ)
    (hz : MeasurePreserving Z μ (stdGaussian (Space m)))
    (hu : MeasurePreserving G μ (stdGaussian (Space m)))
    (hi : IndepFun X (fun ω => R ω + Z ω) μ)
    (hj : IndepFun R G μ) (hk : IndepFun (fun ω => (X ω,S ω)) G μ)
    (hc : Measurable C) (hA : Measurable A) (hb : Measurable B) (hd : Measurable D)
    (ha' : MemLp A 2 μ) (hd' : MemLp (D ∘ S) 2 μ)
    (hc' : (fun ω => A ω + D (S ω)) = receivedA X R Z a)
    (hJ : klDiv (μ.map J) ((GaussianInputs.normal r v.g).prod (GaussianInputs.normal m v.g)) ≠ ∞)
    (hI : mi μ L J ≠ ∞) {price : ℝ≥0∞} (hp : price ≠ ∞)
    (hcost : mi μ (fun ω => (L ω,C ω)) J ≤ mi μ L J + price) :
    pairH μ B A v.g v.g - 2 * (mi μ L J).toReal -
        2 * (klDiv (μ.map L) (GaussianInputs.normal l (v.p+k.θ))).toReal ≤
      directRef x d w j v - FramePilotRef.loss x d w j v k.θ +
        freshH μ L C X B k.θ v.g + 2 * price.toReal +
        OutputError.direct k v (risk μ R Z G) := by
  obtain ⟨hm,hN⟩ := Draw.facts x h
  have hx : Measurable X := (measurable_of_finite b.act).comp hm.measurable
  have hl : Measurable L := ((measurable_of_finite b.lo).comp hm.measurable).add hN
  have hP : 0 < P0 v.g v.s + v.g := add_pos (zero_lt_one.trans_le (OutputError.first_power hv)) hv.hg
  obtain ⟨hg,hf,he⟩ := recenter μ hv.hg hP hl hc hA hb hd ha' hd' hJ hI hp hcost
  rw [hc'] at hf he
  obtain ⟨hfi,hc₁⟩ := continue_direct x d w j v b hv ha ht h hr (hc.prodMk hb)
    hr' hz hu hi hj hk hf
  have hfin := after_finite x d w j v b hv (hv.hg.trans ht) h (hc.prodMk hb) hfi
  have hc₂ := keep_reading μ hl hx hc hb hfin hg
  rw [low_marginal (I := I) (N := N) x d w j v b h] at hc₁
  linarith only [he,hc₁,hc₂]

end Six.OutputSecond
