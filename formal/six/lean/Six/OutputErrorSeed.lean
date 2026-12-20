import Six.OutputErrorCommon
import Six.OutputAxesCanonical
import Six.PilotSeed

/-! # Drawing the true message together with the clean pilot

The label is sampled from the early pilot and the transmitted index.
The private Gaussian is attached last and remains independent when
the other observations and the transmitted index are retained.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel MeasureTheory ProbabilityTheory Smoothed Real
  PilotCharge Comparison OutputSecond.Canonical
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n : ℕ} (y : Word n) (k : Constants) (G : Design y) (s : Labels y k G)
    {v : Reference} {i j : Row} (h : PilotCharge.Record y k G s v i j)
    (S : Finset (Fin G.dimK)) (b : ℕ)

local notation "A" => Space G.dimV
local notation "E" => Space G.dimK
local notation "U" => Space (Fintype.card (Sᶜ : Finset (Fin G.dimK)))
local notation "B" => Space b
local notation "η" => stdGaussian A
local notation "γ" => stdGaussian B
local notation "δ" => stdGaussian U
local notation "Ω" => y.I × E × unitInterval
def wordSeed : Measure Ω := Measure.prod y.p.dist (Measure.prod (stdGaussian E) (volume : Measure unitInterval))

instance word_seed_probability : IsProbabilityMeasure (wordSeed y G) := by
  unfold wordSeed
  infer_instance

local notation "π₀" => wordSeed y G

abbrev Seed := (Ω × (U × A)) × A
abbrev Extended := (Seed y G S × B) × B

def seedLaw := ((π₀).prod ((δ).prod η)).prod η
def extendedLaw := ((seedLaw y G S).prod γ).prod γ

instance seed_probability : IsProbabilityMeasure (seedLaw y G S) := by
  unfold seedLaw
  infer_instance

instance extended_probability : IsProbabilityMeasure (extendedLaw y G S b) := by
  unfold extendedLaw
  infer_instance

def seedCode (z : Seed y G S) := z.1.1.1
def message (z : Extended y G S b) := seedCode y G S z.1.1

theorem message_meas : Measurable (message y G S b) := measurable_fst.fst.fst.fst.fst

private def decision :=
  (PilotSeed.exists_draw s h.measurable_weight h.measurable_post).choose

def sourceRead (z : Ω) : SyncJoin.Source y G :=
  let u := centers y k G z.1 + z.2.1
  (u,decision y k G s h (z.1,u,z.2.2),G.code z.1)

theorem source_read_law :
    MeasurePreserving (sourceRead y k G s h) π₀ (SyncJoin.source y k G s h) := by
  let f (z : Ω) :=
    let u := centers y k G z.1 + z.2.1
    ((u,decision y k G s h (z.1,u,z.2.2)),G.code z.1)
  have he := (PilotSeed.exists_draw s h.measurable_weight h.measurable_post).choose_spec
  have hm : Measurable (decision y k G s h) := he.1
  have hu : Measurable (fun z : Ω => centers y k G z.1 + z.2.1) :=
    ((measurable_of_finite _).comp measurable_fst).add measurable_snd.fst
  have hp : MeasurePreserving f π₀ (hotJoint y k G s h) :=
    ⟨(hu.prodMk (hm.comp (measurable_fst.prodMk (hu.prodMk measurable_snd.snd)))).prodMk
      ((measurable_of_finite G.code).comp measurable_fst),he.2⟩
  have hq : MeasurePreserving MeasurableEquiv.prodAssoc (hotJoint y k G s h)
      (SyncJoin.source y k G s h) := by
    refine ⟨MeasurableEquiv.prodAssoc.measurable,?_⟩
    rw [hotJoint,Measure.compProd_assoc']
    rfl
  exact hq.comp hp

def link (z : Seed y G S) : Base y G S :=
  (((sourceRead y k G s h z.1.1,z.1.2.1),z.2),z.1.2.2)

def lifted (z : Extended y G S b) : State y G S b :=
  ((link y k G s h S z.1.1,z.1.2),z.2)

theorem link_law :
    MeasurePreserving (link y k G s h S) (seedLaw y G S) ((cleanLaw y k G s h S).prod η) := by
  let M := SyncJoin.source y k G s h
  have hu := (measurePreserving_prodAssoc M δ η).symm.comp
    ((source_read_law y k G s h).prod (MeasurePreserving.id ((δ).prod η)))
  exact (flip_law (M.prod δ) η η).comp (hu.prod (MeasurePreserving.id η))

theorem lifted_law :
    MeasurePreserving (lifted y k G s h S b) (extendedLaw y G S b) (sample y k G s h S b) :=
  ((link_law y k G s h S).prod (MeasurePreserving.id γ)).prod (MeasurePreserving.id γ)

end Six.OutputError.Pilot
