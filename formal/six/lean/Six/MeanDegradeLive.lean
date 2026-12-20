import Six.MeanDegradeOriginal
import Six.MeanDegradeLow
import Six.MeanDegradeSlots
import Six.DirectSimOriginalLow
import Six.HighWitness

/-! Initial readings on the original experiment. The weak observation
retains the message, and the common low observation retains the pilot.
Both additional noises are then independent of the full high reading. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison FrameBridge Frames FrameLabel FrameClean CrossWeak
  TerminalRows HeatBlocks SyncJoin
open scoped ENNReal Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)

local notation "e" => T.disclosure.experiment
local notation "a" => dA k v b
local notation "c" => dE v b
local notation "m" => Fintype.card (parts d w (!j))
local notation "l" => Fintype.card (bothLow d w)
local notation "p" => Fintype.card (lowSet x d w j v)
local notation "Y" => T.originalPair D.ξ a c
local notation "X" => T.originalX D.ξ a c
local notation "U" => T.originalU D.ξ
local notation "A" => weakMap d w j
local notation "L" => lowArrange d w j x v
local notation "μ" => T.originalBase b
local notation "G" => gaussian (axes (count d w (!j))) (fun i => v.g+increment d w (!j) k v b i)
local notation "H" => normal l (v.g*(1-k.θ))
local notation "ρ" => Measure.prod H G

def bare (ω : (e).Ω) : Space (count d w (!j)) × Space l :=
  (√v.g • A (DirectSim.weakSignal d w j (x.X ((e).msg ω))),
   √v.g • L (DirectSim.lowSignal d w j x v (T.pilotWord D.ξ ω)))

def additions (T : Table t x d w j) (z : T.OriginalPoint) :=
  (√v.g • L z.2.2,√v.g • A z.2.1.1)

theorem bare_meas : Measurable (bare D) := by
  have hx := (measurable_of_finite x.X).comp (e).msg_meas
  have hp := hx.add (D.measurable.const_smul (√k.θ))
  have ha := (DirectSim.weakSignal d w j).continuous_of_finiteDimensional.measurable
  have hl := (DirectSim.lowSignal d w j x v).continuous_of_finiteDimensional.measurable
  exact (((A).continuous.measurable.comp (ha.comp hx)).const_smul (√v.g)).prodMk
    (((L).continuous.measurable.comp (hl.comp hp)).const_smul (√v.g))

theorem bare_sum (z : T.OriginalPoint) :
    (√v.g • A (X z).1,√v.g • L (U z)) = bare D z.1 + (additions T z).swap := by
  simp only [FrameClean.Table.originalX,FrameClean.Table.originalU,Prod.fst_add,
    FrameClean.Table.originalPair,map_add,smul_add,bare,additions,Prod.swap_prod_mk,
    Prod.mk_add_mk]

theorem bare_law {δ : ℝ} (hv : Valid v δ) :
    MeasurePreserving (fun z => ((bare D z.1,(X z).2),additions T z))
      μ (((μ).map (fun z => (bare D z.1,(X z).2))).prod ρ) := by
  have hu := (GaussianInputs.scale (√v.g) (sub_nonneg.mpr k.θ_le)).comp
    (normal_map L (1-k.θ))
  rw [sq_sqrt hv.hg.le] at hu
  let F (z : (e).Ω × Space m) := (bare D z.1,(Y z.1).2+z.2)
  have hf : Measurable F := ((bare_meas D).comp measurable_fst).prodMk
    (((T.original_meas D.ξ a c D.measurable).snd.comp measurable_fst).add measurable_snd)
  exact original_product (e).law (normal m b.d) (weak_normal d w j k v b hv) hu hf

theorem bare_lp {δ : ℝ} (hv : Valid v δ)
    (hi : MemLp X 2 μ) (hj : MemLp U 2 μ) :
    MemLp (fun z => bare D z.1) 2 μ := by
  let : IsProbabilityMeasure ((μ).map (fun z => (bare D z.1,(X z).2))) :=
    (Measure.isProbabilityMeasure_map_iff (bare_law D b hv).measurable.fst.aemeasurable).mpr inferInstance
  have hp : MeasurePreserving (additions T) μ ρ :=
    measurePreserving_snd.comp (bare_law D b hv)
  exact clean_lp A L v.g hi hj hp (bare_sum D b)

end Six.MeanDegrade
