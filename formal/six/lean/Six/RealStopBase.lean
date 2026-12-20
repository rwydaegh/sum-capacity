import Six.RealStopDraw
import Six.RealStopMask
import Six.RealStopSlots

/-! The two kept coordinates of the direct pilot and the complementary
coordinates of the opposite pilot supply the initial center. The other
noise terms come from the independent Gaussian of the heat path. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameLabel FrameClean Frames
open scoped Classical RealInnerProductSpace

section Bare

variable {n : ℕ} {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n))
    (z : ι → Bool × Bool) (x y : Word n) (a : ℝ)

def rawWord (u : (x.I × y.I) × Space n × Space n) :=
  (x.join y a).X u.1 + mask e (Prod.snd ∘ z) u.2.1 + a • mask e (Prod.fst ∘ z) u.2.2

theorem rawWord_meas : Measurable (rawWord e z x y a) :=
  (((measurable_of_finite (x.join y a).X).comp measurable_fst).add
    ((mask e (Prod.snd ∘ z)).continuous.measurable.comp measurable_snd.fst)).add
    (((mask e (Prod.fst ∘ z)).continuous.measurable.comp measurable_snd.snd).const_smul a)

set_option maxHeartbeats 600000 in
theorem rawWord_lp (θ : ℝ) : MemLp (rawWord e z x y a) 2
    ((x.p.dist.prod y.p.dist).prod ((normal n θ).prod (normal n θ))) := by
  have hf : MemLp (fun u : x.I × y.I => x.X u.1 + a • y.X u.2) 2 (x.p.dist.prod y.p.dist) :=
    (memLp_two_iff_integrable_sq_norm (measurable_of_finite _).aestronglyMeasurable).mpr
      Integrable.of_finite
  have hn : MemLp id 2 (normal n θ) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr (normal_energy _ _)
  have h₁ := hn.continuousLinearMap_comp (mask e (Prod.snd ∘ z))
  have h₂ := (hn.continuousLinearMap_comp (mask e (Prod.fst ∘ z))).const_smul a
  exact ((hf.comp_fst ((normal n θ).prod (normal n θ))).add
    ((h₁.comp_fst (normal n θ)).comp_snd (x.p.dist.prod y.p.dist))).add
    ((h₂.comp_snd (normal n θ)).comp_snd (x.p.dist.prod y.p.dist))

end Bare

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw) (a : ℝ)

local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "I" => active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "μ" => Measure.prod (Measure.prod T.disclosure.experiment.law U.disclosure.experiment.law) (normal q k.θ)
local notation "E" => FrameLabel.direct d w (!j)
local notation "Z" => tags d w (!j)

def baseWord := rawWord E Z x y a ∘ rawPair D F

theorem baseWord_meas : Measurable (baseWord D F a) :=
  (rawWord_meas E Z x y a).comp (rawPair_law D F).measurable

theorem baseWord_lp : MemLp (baseWord D F a) 2 μ :=
  (rawWord_lp E Z x y a k.θ).comp_measurePreserving (rawPair_law D F)

end Six.EntranceReal.Stop
