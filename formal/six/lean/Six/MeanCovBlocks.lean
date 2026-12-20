import Six.DirectSimCentered
import Six.MeanCovJoined
import Six.MeanDegradeJoined
import Six.MeanDegradeSlots
import Six.MeanDegradeLow

/-! On the physical second source the covariance statistic only uses
the moments of the original table and its increments. -/

noncomputable section
namespace Six.MeanCov
open MeasureTheory ProbabilityTheory Letters.Channel Real Comparison SyncJoin
  FrameLabel Frames DirectSim FrameClean CostLow MeanDegrade
open scoped Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j) (ξ : T.disclosure.experiment.Ω → Space n)
    (a c : ℝ) (b : Heats)

local notation "e" => T.disclosure.experiment
local notation "X" => T.originalX ξ a c
local notation "U" => T.originalU ξ
local notation "S" => slots d w (!j)
local notation "A" => weakMap d w j
local notation "D" => lowArrange d w j x v

variable {r l E : ℝ} (J : Joined (T.originalBase b) (T.originalX ξ a c) (T.originalU ξ) r l E)
    (s : Setup (pilotSize d w (!j)) (Fintype.card (parts d w (!j))))
    {R : T.disclosure.experiment.Ω → unitInterval}

set_option maxHeartbeats 600000 in
theorem blocks (hg : 0 ≤ v.g) (hq : s.q = b.q)
    (hz : MeasurePreserving (fun ω => ((e).msg ω,ξ ω,R ω))
      (e).law (x.p.dist.prod ((stdGaussian (Space n)).prod volume))) :
    s.cov J.law (MeanDegrade.second S A D v.g s X U) =
      (√b.q)⁻¹^2 * (v.g * (cross (T.originalBase b) (Prod.fst ∘ X) (Prod.snd ∘ X) +
        cross (T.originalBase b) U (Prod.snd ∘ X))) := by
  let K := ((lowOrder d w j x v).trans (Fintype.equivFin (TerminalRows.lowSet x d w j v)))
  have hl : ∀ z i, D z i = z (K i) := fun _ _ => rfl
  have hm := hz.measurable.snd.fst
  have he := joined S A D v.g J (I := (weakOrder d w j).symm) (K := K)
    (weak_map d w j) hl hg (T.originalX_meas ξ a c hm) (T.originalU_meas ξ hm)
    (T.originalX_lp ξ a c b hz) (T.originalU_lp ξ b hz)
  refine (encoded J.law (diff S A D v.g X U) (warm X) s).trans ?_
  rw [hq,he]

end Six.MeanCov
