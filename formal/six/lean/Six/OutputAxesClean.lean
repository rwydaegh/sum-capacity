import Six.OutputAxes
import Six.OutputAxesActive
import Six.OutputAxesRest

/-! Separate the clean high reading from the remaining active and
shared coordinates. A final permutation puts the latter two in a
single Euclidean space of the same dimension as the direct part. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs FrameLabel Frames Comparison PilotCharge MeasureTheory
  SyncJoin
open scoped Classical RealInnerProductSpace

section Abstract

variable {b q m h r : ℕ} (F : Space r ≃ᵐ Space b × Space q)
    (L : Space (m+q) ≃ₗᵢ[ℝ] Space h)

private def combineClean : Space r × Space m ≃ᵐ Space b × Space h :=
  ((F.prodCongr (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc).trans
    ((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.prodComm.trans (pack m q)).trans L.toMeasurableEquiv))

private theorem combineClean_apply (z : Space r × Space m) :
    combineClean F L z = ((F z.1).1,L (stack z.2 (F z.1).2)) := rfl

private theorem combineClean_normal (t : ℝ)
    (hf : (normal r t).map F = (normal b t).prod (normal q t)) :
    ((normal r t).prod (normal m t)).map (combineClean F L) =
      (normal b t).prod (normal h t) := by
  have hp : MeasurePreserving F (normal r t) ((normal b t).prod (normal q t)) :=
    ⟨F.measurable,hf⟩
  have hs : MeasurePreserving Prod.swap ((normal q t).prod (normal m t))
      ((normal m t).prod (normal q t)) := Measure.measurePreserving_swap
  have he := (MeanDegrade.normal_map L t).comp ((MeanDegrade.stack_noise m q t).comp hs)
  exact (((MeasurePreserving.id (normal b t)).prod he).comp
    ((measurePreserving_prodAssoc (normal b t) (normal q t) (normal m t)).comp
      (hp.prod (MeasurePreserving.id (normal m t))))).map_eq

private theorem combineClean_norm (hn : ∀ z, ‖(F z).1‖^2 + ‖(F z).2‖^2 = ‖z‖^2)
    (z : Space r × Space m) :
    ‖(combineClean F L z).1‖^2 + ‖(combineClean F L z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
  change ‖(F z.1).1‖^2 + ‖L (stack z.2 (F z.1).2)‖^2 = _
  rw [LinearIsometryEquiv.norm_map,stack_sq,← hn]
  ring

end Abstract

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)

local notation "I" => Frames.active d w j
local notation "r" => Fintype.card (parts d w (!j))
local notation "b" => MeanDegrade.count d w j
local notation "h" => Fintype.card (parts d w j)
local notation "q" => Fintype.card (AngleTerminal.indices d w)
local notation "m" => dimA x d w (!j) v

theorem dimA_count : dimA x d w j v = b := by
  have he := Module.finrank_eq_card_basis (activeBasis x d w j v).toBasis
  simpa only [Space,finrank_euclideanSpace_fin] using he

theorem clean_size : m+q = h := by
  rw [dimA_count,MeanDegrade.part_count]

theorem clean_total : r+m = b+h := by
  rw [restSplit_size,← clean_size x d w j v,add_assoc,add_comm q]

def cleanArrange : Space (m+q) ≃ₗᵢ[ℝ] Space h :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (clean_size x d w j v))

def cleanSplit : Space r × Space m ≃ᵐ Space b × Space h :=
  combineClean (restSplit d w j) (cleanArrange x d w j v)

local notation "G" => cleanSplit x d w j v

theorem cleanSplit_apply (z : Space r × Space m) :
    (G) z = ((restSplit d w j z.1).1,
      cleanArrange x d w j v (stack z.2 (restSplit d w j z.1).2)) :=
  combineClean_apply (restSplit d w j) (cleanArrange x d w j v) z

theorem cleanSplit_norm (z : Space r × Space m) :
    ‖((G) z).1‖^2 + ‖((G) z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2 :=
  combineClean_norm (restSplit d w j) (cleanArrange x d w j v) (restSplit_norm d w j) z

theorem cleanSplit_normal (t : ℝ) :
    ((normal r t).prod (normal m t)).map G = (normal b t).prod (normal h t) :=
  combineClean_normal (restSplit d w j) (cleanArrange x d w j v) t (restSplit_normal d w j t)

end Six.OutputSecond
