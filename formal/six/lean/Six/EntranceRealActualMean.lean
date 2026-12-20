import Six.EntranceRealLabelsPhysical
import Six.EntranceRealSimulate
import Six.EntranceRealPower

/-! Conditional centering before the two extra readings. The sum of
the centered symbols is determined by the two original labels. -/

noncomputable section
namespace Six.EntranceReal.Measured

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison Comparison.TwoRows HighExtras
  PilotCharge FrameLabel FrameClean FrameBridge MeanDegrade
open scoped ENNReal ProbabilityTheory Classical

private theorem centered_map {m r l : ℕ} (p : Law (Fin r)) (X : Fin r → Space m)
    (M : Space m →ₗ[ℝ] Space l) (i : Fin r) :
    center p (M ∘ X) i = M (center p X i) := by
  simp only [center,Function.comp_apply,map_sub,map_sum,map_smul]

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {i j : Bool}
    {T : Table t x d w i} {U : Table t y d w j}


local notation "F" => FrameLabel.design d w i x v
local notation "G" => FrameLabel.design d w j y v
local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "S" => FrameCleanRef.shared d w i
local notation "L" => ResidualProject.project d w j
local notation "J" => ResidualProject.order d w i

set_option maxHeartbeats 600000 in
theorem Label.split (p : Label T) (r : Label U) (a : ℝ) (z : (A).Ω × (B).Ω) :
    (original T U a).X (p.joint r z) (Label.symbol T U z) =
      (interferer T).X (p.read z.1) (code T z.1) +
        Padding.signal (F).basis S J L a ((interferer U).X (r.read z.2) (code U z.2)) := by
  let c := (T.s (p.read z.1).1).post (p.read z.1).2
  let e := (U.s (r.read z.2).1).post (r.read z.2).2
  let Y := padded x y d w i j v
  change center (mix c e) (Pair.signal (F).symbol Y a) (code T z.1,code U z.2) =
    center c (F).symbol (code T z.1) + Padding.signal (F).basis S J L a
      (center e (G).symbol (code U z.2))
  rw [Pair.centered]
  let M : Space (G).dimV →ₗ[ℝ] Space (F).dimV := (Padding.pad (F).basis S J).comp L
  exact congrArg (fun w : Space (F).dimV => center c (F).symbol (code T z.1) + a • w)
    (centered_map e (G).symbol M (code U z.2))

set_option maxHeartbeats 550000 in
theorem Label.center_joint (p : Label T) (r : Label U) (a : ℝ) :
    ∀ᵐ z ∂(A).law.prod (B).law, (original T U a).X (p.joint r z) (Label.symbol T U z) =
      (F).part (x.X ((A).msg z.1)) - T.directMean z.1 +
        Padding.signal (F).basis S J L a ((G).part (y.X ((B).msg z.2)) - U.directMean z.2) := by
  have hx : MeasurePreserving Prod.fst ((A).law.prod (B).law) (A).law := measurePreserving_fst
  have hy : MeasurePreserving Prod.snd ((A).law.prod (B).law) (B).law := measurePreserving_snd
  filter_upwards [hx.quasiMeasurePreserving.ae p.centered,
    hy.quasiMeasurePreserving.ae r.centered] with z h₁ h₂
  rw [p.split r a z]
  exact congrArg₂ (· + ·) h₁ (congrArg (Padding.signal (F).basis S J L a) h₂)

end Six.EntranceReal.Measured
