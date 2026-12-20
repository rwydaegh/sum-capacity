import Six.DirectSimTable
import Six.DirectSimScales

/-! At the manuscript's scales, one small-gain condition suffices for
both the physical generation and the degradation from heat D+4. -/

noncomputable section
namespace Six.FrameClean.Table

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs DirectSim CrossWeak
  Comparison FrameLabel Frames TerminalRows PilotCharge AngleBridge AngleGeometry FrameBridge
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "e" => T.disclosure.experiment

variable {i z : Row} (h : PilotCharge.Record x k (design d w j x v) T.s v i z)
    {Z : T.disclosure.experiment.Ω → Space n} {R : T.disclosure.experiment.Ω → unitInterval}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : Ω → T.TestPoint} (b : Heats) {δ s : ℝ}

local notation "a" => dA k v b
local notation "c" => dE v b

theorem warm_margin (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s) :
    (c)^2*(v.g*v.r+h.r) ≤ s := by
  have hd : v.g*v.r+h.r ≤ b.D+5 := by
    linarith only [h.small,h.r_small,b.H_pos,b.D_ge]
  have hp := add_nonneg h.private_nonnegative h.r_pos.le
  exact (mul_le_mul (dE_bound v b hv) hd hp (mul_nonneg (by norm_num) hv.hg.le)).trans hg

theorem input_simulate (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,Z ω,R ω)) (e).law
      (x.p.dist.prod ((stdGaussian (Space n)).prod volume)))
    (hp : MeasurePreserving π μ (T.withReadings h)) :
    (μ.prod (topup d w j x v k b c s h.r)).map (fun z =>
      ((weakSignal d w j (x.X ((e).msg (π z.1).1.1.1)) + T.unitNoise (π z.1) + z.2.1.1,
        highSignal d w j a c (x.X ((e).msg (π z.1).1.1.1)) +
          highSignal d w j a 0 (T.pilotNoise Z (π z.1)) +
          warmNoise d w j c (π z.1).1.1.2 + z.2.1.2),
        lowSignal d w j x v (x.X ((e).msg (π z.1).1.1.1)) +
          lowSignal d w j x v (T.pilotNoise Z (π z.1)) + z.2.2)) =
      LowShift.simulate (observedLow x d w j v (b.D+4) 1) (fresh d w j v k b a c s)
        (process d w j x v a c) := by
  have he := T.warm_margin h b hv hg
  have hs : 0 ≤ s :=
    (mul_nonneg (sq_nonneg _) (add_nonneg h.private_nonnegative h.r_pos.le)).trans he
  exact (T.input_target h b hv (dA_pos k v b hv).le (dE_pos v b hv).le hs he hz hp).trans
    (canonical_simulate v k b d w j x hv hg)

end Six.FrameClean.Table
