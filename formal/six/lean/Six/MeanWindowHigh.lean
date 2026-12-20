import Six.MeanWindowHighForm
import Six.MeanWindowHighIdeal
import Six.MeanWindowHighCompare
import Six.MeanWindowHighResidual

/-! A uniform lower and upper bound for the high reading in the original
experiment. The private pilot perturbation and shared residual together
cost at most 24g times squared test-vector length in the comparison. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge Frames AngleBridge AngleGeometry DirectSim HighShared Real
  CrossWeak MeanWindowHigh FrameCov HeatBlocks
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "e" => T.disclosure.experiment
local notation "m" => Fintype.card (parts d w (!j))
local notation "l" => Fintype.card (weak d w j)
local notation "p" => Fintype.card (TerminalRows.lowSet x d w j v)

variable (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
    {R : T.disclosure.experiment.Ω → unitInterval} {δ : ℝ}

local notation "a" => dA k v b
local notation "c" => dE v b

set_option maxHeartbeats 600000 in
theorem high_signal_bounds (hv : Valid v δ) (hg : v.g ≤ 1/1000) (ht : t.δ ≤ 1)
    (hb : Bounds x v.g (MeanCov.lowProj d w j))
    (hc : ∀ z, ⟪z,sigma x v.g z⟫ ≤ 8*‖z‖^2)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume))) (u : Space m) :
    1/64*‖u‖^2 ≤ (∫ ω, ⟪u,(T.originalPair ξ a c ω).2⟫^2 ∂(e).law) ∧
    (∫ ω, ⟪u,(T.originalPair ξ a c ω).2⟫^2 ∂(e).law) ≤ 49*‖u‖^2 := by
  let X (ω : (e).Ω) := highSignal d w j a c (x.X ((e).msg ω))
  let Y (ω : (e).Ω) := (T.originalPair ξ a c ω).2
  let A (ω : (e).Ω) := highSignal d w j a 0 (√k.θ • ξ ω)
  let B (ω : (e).Ω) := warmNoise d w j c (T.directResidual ω)
  have hp : MeasurePreserving (e).msg (e).law x.p.dist :=
    (measurePreserving_fst (μ := x.p.dist)
      (ν := (stdGaussian (Space n)).prod (volume : Measure unitInterval))).comp hz
  have hn : MemLp ξ 2 (e).law := IsGaussian.memLp_two_id.comp_measurePreserving (T.ambient hz)
  have hx : MemLp X 2 (e).law :=
    (T.pilot_center ξ hz).1.1.continuousLinearMap_comp (highSignal d w j a c).toContinuousLinearMap
  have hy : MemLp Y 2 (e).law := (T.originalPair_center ξ a c hz).1.snd
  have ha : MemLp A 2 (e).law :=
    (hn.const_smul (√k.θ)).continuousLinearMap_comp (highSignal d w j a 0).toContinuousLinearMap
  have hr : MemLp B 2 (e).law := T.shared_residual_lp c
  have he (ω : (e).Ω) : ⟪u,Y ω⟫ = ⟪u,X ω⟫ + ⟪u,A ω⟫ - ⟪u,B ω⟫ := by
    rw [← inner_add_right,← inner_sub_right]
    exact congrArg (fun z => ⟪u,z⟫) (T.high_decomposition ξ a c ω)
  obtain ⟨hl,hu⟩ := ideal_bounds d w j x k v b hv hb hc hp u
  exact change_bounds (hx.const_inner (𝕜 := ℝ) u) (hy.const_inner (𝕜 := ℝ) u) (ha.const_inner (𝕜 := ℝ) u) (hr.const_inner (𝕜 := ℝ) u)
    he hg (sq_nonneg ‖u‖) hl hu (pilot_bound d w j k v b hv (T.ambient hz) u)
    ((T.shared_residual_bound c ht u).trans
      (mul_le_mul_of_nonneg_right (dE_bound v b hv) (sq_nonneg ‖u‖)))

set_option maxHeartbeats 600000 in
theorem high_reading_bounds (hv : Valid v δ) (hg : v.g ≤ 1/1000) (ht : t.δ ≤ 1)
    (hb : Bounds x v.g (MeanCov.lowProj d w j))
    (hc : ∀ z, ⟪z,sigma x v.g z⟫ ≤ 8*‖z‖^2)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume))) (u : Space m) :
    1/64*‖u‖^2 ≤ (∫ ω, ⟪u,(T.originalX ξ a c ω).2⟫^2 ∂T.originalBase b) ∧
    (∫ ω, ⟪u,(T.originalX ξ a c ω).2⟫^2 ∂T.originalBase b) ≤ 50*‖u‖^2 := by
  let L := gaussian (DirectSim.basis l) (weakHeat d w j v k b)
  let H := normal m b.d
  let U := normal p (1-k.θ)
  obtain ⟨hd,hd',_⟩ := heat_bounds b
  have hh : MeasurePreserving (fun z => z.1.2) ((L.prod H).prod U) H :=
    (measurePreserving_snd (μ := L) (ν := H)).comp measurePreserving_fst
  have hi : MemLp (fun ω => (T.originalPair ξ a c ω).2) 2 (e).law :=
    (T.originalPair_center ξ a c hz).1.snd
  have he : (∫ ω, ⟪u,(T.originalX ξ a c ω).2⟫^2 ∂T.originalBase b) =
      (∫ ω, ⟪u,(T.originalPair ξ a c ω).2⟫^2 ∂(e).law) + b.d*‖u‖^2 :=
    fresh_moment hi hh hd u
  rw [he]
  obtain ⟨hl,hu⟩ := T.high_signal_bounds ξ b hv hg ht hb hc hz u
  constructor
  · exact hl.trans (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _)))
  · linarith only [hu,mul_le_mul_of_nonneg_right hd' (sq_nonneg ‖u‖)]

end Six.FrameClean.Table

/-! The covariance window of the high block used by the synchronized
flow. The constants are independent of both words, the frame, the
number of axes, and the choice of Gaussian partners. -/

namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Comparison
  FrameBridge FrameLabel PilotCharge DirectSim CrossWeak MeanWindowHigh FrameCov SyncJoin CostLow
open scoped ENNReal ProbabilityTheory Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (ξ : T.disclosure.experiment.Ω → Space n) (b : Heats)
    {R : T.disclosure.experiment.Ω → unitInterval} {δ : ℝ}
    {a l p : ℕ} (e : Fin a ⊕ Fin l ≃ Fin p)
    (A : Space (Fintype.card (weak d w j)) ≃ₗᵢ[ℝ] Space a)
    (L : Space (Fintype.card (TerminalRows.lowSet x d w j v)) ≃ₗᵢ[ℝ] Space l)
    (s : Setup p (Fintype.card (parts d w (!j)))) {V H E : ℝ}

local notation "D" => T.disclosure.experiment
local notation "X" => T.originalX ξ (dA k v b) (dE v b)
local notation "U" => T.originalU ξ
local notation "hDim" => Fintype.card (parts d w (!j))
local notation "Z" => MeanDegrade.second e A L v.g s X U

set_option maxHeartbeats 600000 in
theorem high_window (J : Joined (T.originalBase b) X U V H E)
    (hv : Valid v δ) (hg : v.g ≤ 1/1000) (ht : t.δ ≤ 1)
    (hb : Bounds x v.g (MeanCov.lowProj d w j))
    (hc : ∀ z, ⟪z,sigma x v.g z⟫ ≤ 8*‖z‖^2)
    (hz : MeasurePreserving (fun ω => ((D).msg ω,ξ ω,R ω)) (D).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hq : s.q = b.q) (u : Fin hDim → ℝ) :
    1/256 * (∑ i, u i^2) ≤ form (highMatrix (n := p) (m := hDim) J.law Z) u ∧
    form (highMatrix (n := p) (m := hDim) J.law Z) u ≤ 128 * (∑ i, u i^2) := by
  have hh : 1 ≤ s.q ∧ s.q ≤ 3 := hq.symm ▸ (heat_bounds b).2.2
  exact second_window e A L v.g s J (T.originalX_meas ξ _ _ hz.measurable.snd.fst)
    (T.originalU_meas ξ hz.measurable.snd.fst) hv.hg.le
    (T.originalX_moments ξ _ _ b hz) (T.originalU_moments ξ b hz) hh
    (T.high_reading_bounds ξ b hv hg ht hb hc hz) u

end Six.FrameClean.Table
