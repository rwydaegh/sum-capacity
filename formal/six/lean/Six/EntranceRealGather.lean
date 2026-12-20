import Six.EntranceRealMerge
import Six.EntranceRealMeasured
import Six.EntranceRealDrawLaw

/-! The two physical experiments in the measured tables realize the
joint posterior in the active coordinate space. Pilot labels are
rearranged before taking the product of the posteriors. -/

noncomputable section
namespace Six.EntranceReal.Pilots

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison PilotCharge PilotSeed FrameLabel FrameClean
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} (x y : Word n) (k : Constants)
    (F : Design x) (G : Design y)
    (s : Labels x k F) (t : Labels y k G)
    (hs : Measurable (fun z => (s z).weight.prob))
    (ht : Measurable (fun z => (t z).weight.prob))
    (hp : Measurable (fun z i => ((s z).post i).prob))
    (hq : Measurable (fun z i => ((t z).post i).prob))

def gather (z : Tag x F × Tag y G) : Side x y F G := ((z.1.1,z.2.1),(z.1.2,z.2.2))

theorem gather_law :
    MeasurePreserving (gather x y F G)
      ((law x k F ⊗ₘ weightKernel s hs).prod (law y k G ⊗ₘ weightKernel t ht))
      (joint x y k F G s t hs ht) :=
  merge (weightKernel s hs) (weightKernel t ht) (kernel x y k F G s t hs ht)
    (MeasurePreserving.id _) (fun z w => mix_dist (s z).weight (t w).weight)

def single := (law x k F ⊗ₘ weightKernel s hs) ⊗ₘ postKernel s hp

instance single_prob : IsProbabilityMeasure (single x k F s hs hp) := by
  unfold single
  infer_instance

variable (S : Finset (Fin F.dimV)) (V : Letter x y F G → Space F.dimV)

local notation "B" => coarse x y k F G s t hs ht S V hp hq

theorem gather_symbols :
    MeasurePreserving (fun z : (Tag x F × Fin F.count) × (Tag y G × Fin G.count) =>
      (gather x y F G (z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((single x k F s hs hp).prod (single y k G t ht hq))
      ((B).μ ⊗ₘ (B).posterior) := by
  let := (B).prob
  exact merge (postKernel s hp) (postKernel t hq) (B).posterior (gather_law x y k F G s t hs ht)
    (fun z w => mix_dist ((s z.1).post z.2) ((t w.1).post w.2))

end Six.EntranceReal.Pilots

namespace Six.EntranceReal.Measured

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison PilotCharge FrameLabel FrameClean Pilots
open scoped ProbabilityTheory

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j j' : Bool}
    (T : Table t x d w j) (U : Table t y d w j') (a : ℝ)

local notation "F" => FrameLabel.design d w j x v
local notation "G" => FrameLabel.design d w j' y v
local notation "S" => FrameCleanRef.shared d w j
local notation "e" => T.disclosure.experiment
local notation "e'" => U.disclosure.experiment

set_option maxHeartbeats 650000 in
theorem physical :
    ∃ (L : (e).Ω → Tag x F) (R : (e').Ω → Tag y G),
      Measurable L ∧ Measurable R ∧
      (e).labels = MeasurableSpace.comap L inferInstance ∧
      (e').labels = MeasurableSpace.comap R inferInstance ∧
      (original T U a).Tagged ((e).law.prod (e').law)
        (fun z => gather x y F G (L z.1,R z.2))
        (fun z => ((F).code ((e).msg z.1),(G).code ((e').msg z.2))) := by
  obtain ⟨L,hL,h₁,hf⟩ := T.coupled
  obtain ⟨R,hR,h₂,hg⟩ := U.coupled
  have hx : MeasurePreserving (fun z => (L z,(F).code ((e).msg z))) (e).law
      (single x k F T.s T.hw T.hp) :=
    ⟨hL.prodMk ((measurable_of_finite (F).code).comp (e).msg_meas),hf⟩
  have hy : MeasurePreserving (fun z => (R z,(G).code ((e').msg z))) (e').law
      (single y k G U.s U.hw U.hp) :=
    ⟨hR.prodMk ((measurable_of_finite (G).code).comp (e').msg_meas),hg⟩
  refine ⟨L,R,hL,hR,h₁,h₂,?_⟩
  exact (gather_symbols x y k F G T.s U.s T.hw U.hw T.hp U.hp S
    (Pair.signal (F).symbol (padded x y d w j j' v) a)).comp (hx.prod hy)

end Six.EntranceReal.Measured
