import Six.OutputSecondContinue

noncomputable section
/-! What remains of the high-coordinate estimate after continuation
of the direct reading. The retained information includes both the
other two receiver blocks and the interfering disclosures. -/

namespace Six.OutputSecond

open Letters.Channel GaussianInputs PilotCharge FrameLabel FramePilotRef Comparison Real Finset
  Frames FrameCov FrameClean TerminalRows PhasePrice MeasureTheory InformationTheory HeatShift
  ProbabilityTheory
open scoped Classical RealInnerProductSpace ENNReal

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w (!j)) (U : Table t y d w j) (a : ℝ) {δ : ℝ}
    {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B] [StandardBorelSpace B]
    [Nonempty B] {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Ω → x.I}

variable {l m : ℕ} (b : PilotView x d w (!j) v l m)

variable {N : Ω → Space l} {Y : Ω → B} {R Z G : Ω → Space m}

local notation "X" => (b.act ∘ I)
local notation "L" => (fun ω => b.lo (I ω) + N ω)
local notation "V" => (fun ω => (L ω,Y ω))

theorem high_of_rest (hv : Valid v δ) (ha : a^2 = v.g) (hs : 6*√v.g ≤ k.θ)
    (h : Draw x μ I N k.θ)
    (hr : Measurable R) (hy : Measurable Y) (hr' : MemLp R 2 μ)
    (hz : MeasurePreserving Z μ (stdGaussian (Space m)))
    (hu : MeasurePreserving G μ (stdGaussian (Space m)))
    (hi : IndepFun X (fun ω => R ω + Z ω) μ)
    (hj : IndepFun R G μ)
    (hk : IndepFun (fun ω => (X ω,V ω)) G μ)
    (hf : conditionalKL μ (receivedA X R Z a) V (P0 v.g v.s+v.g) ≠ ∞)
    {A : ℝ} {f : Frame} {u : Row}
    (hrest : remainder x y d w j k v a -
      (conditionalH μ (receivedA X R Z a) V (P0 v.g v.s+v.g) -
        2 * (lowLoss x d w (!j) v b k.θ).toReal) -
      2 * (keptInfo μ k.θ L X Y).toReal ≤
      T.info + (Frames.count d w (!j) j : ℝ) * log v.g +
      (cleanHigh y d w j v - givenLabel y d w j v U) +
      shared T U a + A + OutputError.rotation k v f u) :
    High T U a (risk μ R Z G) A f u := by
  have ht : v.g < k.θ := by
    linarith only [hs,(OutputError.powers hv.hg (OutputError.gain_le hv)).1,hv.hg]
  have hc := (continue_direct x d w (!j) v b hv ha ht h hr hy hr' hz hu hi hj hk hf).2
  unfold High
  linarith only [hc,hrest]

end Six.OutputSecond

/-! The innovation may be chosen before specifying the predictor or
the side reading. Both can be measurable functions of all the
retained noises, words and auxiliary data. -/

namespace Six.OutputSecond

open Letters.Channel MeasureTheory ProbabilityTheory Comparison Real Innovation PhasePrice

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool)
    {k : Constants} {v : Reference} {δ : ℝ}
    {m : ℕ} (e : OrthonormalBasis (Frames.active d w j) ℝ (Space m))
    (c : Frames.active d w j → ℝ)
    {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {B : Ω → Space m}

local notation "E" => Space m
local notation "s" => OutputError.sine d w j
local notation "D" => OutputError.d v.g
local notation "M" => Measure.prod (Innovation.law E) μ

def retained (B : Ω → E) (k : Constants) (v : Reference) (z : Raw E × Ω) :=
  (keep e c s k.θ (OutputError.d v.g) z.1 (B z.2),z.2)

theorem retained_measurable (k : Constants) (v : Reference) (hb : Measurable B) :
    Measurable (retained d w j e c B k v) := by
  unfold retained keep
  fun_prop

theorem independent_noise (hv : Valid v δ) (hθ : 0 < k.θ) (hθ' : k.θ ≤ 1/2)
    (hb : Measurable B) {R : Raw E × Ω → E} {V : Raw E × Ω → U}
    (hr : Measurable R) (hy : Measurable V) :
    let W := retained d w j e c B k v
    let Z := fun z : Raw E × Ω => z.1.1
    let G := fun z : Raw E × Ω => Innovation.noise e s k.θ D z.1
    MeasurePreserving Z M (stdGaussian E) ∧
    MeasurePreserving G M (stdGaussian E) ∧
    IndepFun (R ∘ W) G M ∧ IndepFun (V ∘ W) G M ∧
    risk M (R ∘ W) Z G =
      (∫ z, ‖R (W z)‖^2 ∂M) + OutputError.innovation d w j k v := by
  intro W Z G
  obtain ⟨hg,hi,_,he,_⟩ := Innovation.innovation e c s μ B hθ
    (by linarith only [hθ']) (OutputError.d_pos hv.hg) hb
  have hz : MeasurePreserving Z M (stdGaussian E) :=
    (show MeasurePreserving Prod.fst (Innovation.law E) (stdGaussian E)
      from measurePreserving_fst).comp measurePreserving_fst
  exact ⟨hz,hg,hi.symm.comp hr measurable_id,hi.symm.comp hy measurable_id,
    congrArg ((∫ z, ‖R (W z)‖^2 ∂M) + ·) he⟩

end Six.OutputSecond


