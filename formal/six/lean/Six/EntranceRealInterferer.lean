import Six.EntranceRealDisclosure
import Six.EntranceRealMeasured

/-! The other sender alone, without restriction to the shared axes.
The divergence at the selected heat agrees exactly with the deviation
charged in the clean posterior table. -/

noncomputable section
namespace Six.EntranceReal.Pilots

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison PilotCharge FrameLabel FrameClean Finset
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} (x : Word n) (k : Constants)
    (F : Design x) (s : Labels x k F)
    (hs : Measurable (fun z => (s z).weight.prob))
    (hp : Measurable (fun z i => ((s z).post i).prob))

def alone : Classes (Fin F.count) (Fin F.dimV) (Space F.dimV) (Tag x F) where
  e := F.basis
  row i := decide (F.Q i ≠ 0)
  μ := law x k F ⊗ₘ PilotSeed.weightKernel s hs
  prob := inferInstance
  x := F.symbol
  q z := (s z.1).post z.2
  p z := (s z.1).post z.2
  hq := measurable_from_prod_countable_left fun i => (measurable_pi_apply i).comp hp
  hp := measurable_from_prod_countable_left fun i => (measurable_pi_apply i).comp hp

local notation "B" => alone x k F s hs hp

theorem alone_eq (r : ℝ) :
    (B).heated F.Q r = ∫ z, deviation x k F s r z ∂law x k F := by
  let := (B).prob
  have hi := regular_refined (B).e F.Q (B).μ (B).p (B).q (B).x (B).hp (B).hq (fun _ => r)
  unfold Classes.heated cost
  erw [Measure.integral_compProd hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (∫ i, HeatBlocks.D F.basis ((s z).post i) ((B).X (z,i)) F.Q (fun _ => r)
      ∂(s z).weight.dist) = _
  rw [Law.integral_dist]
  refine sum_congr rfl fun i _ => ?_
  have he : ((conditional x k F z).fiber (s z) i).X = (B).X (z,i) := by
    funext l
    simp only [conditional,Word.fiber,Word.μ,center,smul_sub,sum_sub_distrib,
      ← sum_smul,((s z).post i).total,one_smul,Classes.X,alone]
    abel
  rw [he]
  rfl

end Six.EntranceReal.Pilots

namespace Six.EntranceReal.Measured

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison PilotCharge FrameLabel FrameClean

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => FrameLabel.design d w j x v

def interferer := Pilots.alone x k F T.s T.hw T.hp

theorem heated (r : ℝ) :
    (interferer T).heated (F).Q r = T.dev r :=
  Pilots.alone_eq x k F T.s T.hw T.hp r

theorem offset_bounds (i : Fin (F).dimV) : 0 ≤ (F).Q i ∧ (F).Q i ≤ t.r := by
  rcases FrameLabel.reference d w j x v i with hi|hi
  · rw [hi]
    exact ⟨le_rfl,t.r_pos.le⟩
  · rw [hi]
    exact ⟨t.private_nonnegative,by linarith only [t.small,t.r_pos]⟩

end Six.EntranceReal.Measured
