import Six.CrossWeakTransport
import Six.DirectSimMoment

/-! # Adding the independent receiver word and restoring the unused noise -/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Concatenation

variable {l m n p : ℕ} {ι κ : Type} [MeasurableSpace ι] [MeasurableSpace κ]
    (μ : Measure ι) (ν : Measure κ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : Measure (Space l × Space m)) [IsProbabilityMeasure P]
    (N : Measure (Space n × Space p)) [IsProbabilityMeasure N]
    (Q : Measure (Space n × Space p))

local notation "E" => Space l × Space m
local notation "F" => Space n × Space p

def emit (f : ι → E) := (μ.prod P).map (fun z => f z.1 + z.2)

variable {f : ι → Space l × Space m} {g : κ → Space n × Space p}
    {h : Space l × Space m → Space n × Space p}

theorem emit_add (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (ha : ∀ x y, h (x+y) = h x + h y)
    (hp : MeasurePreserving (fun z => h z.1 + z.2) (P.prod N) Q) :
    shift ((emit μ P f).map h) (emit ν N g) =
      emit (ν.prod μ) Q (fun z => g z.1 + h (f z.2)) := by
  let X := fun z : ι × (E) => f z.1 + z.2
  let Y := fun z : κ × (F) => g z.1 + z.2
  have hx : Measurable X := (hf.comp measurable_fst).add measurable_snd
  have hy : Measurable Y := (hg.comp measurable_fst).add measurable_snd
  have hz : Measurable (fun z : (κ × ι) × F => g z.1.1 + h (f z.1.2) + z.2) :=
    ((hg.comp measurable_fst.fst).add (hh.comp (hf.comp measurable_fst.snd))).add measurable_snd
  have hs := (Measure.measurePreserving_swap.prod hp).comp (regroup_law μ P ν N)
  unfold shift emit
  erw [Measure.map_map hh hx, Measure.map_prod_map _ _ (hh.comp hx) hy,
    Measure.map_map (measurable_fst.add measurable_snd) ((hh.comp hx).prodMap hy),
    ← hs.map_eq,Measure.map_map hz hs.measurable]
  congr 1
  funext z
  change h (f z.1.1 + z.1.2) + (g z.2.1 + z.2.2) =
    g z.2.1 + h (f z.1.1) + (h z.1.2 + z.2.2)
  rw [ha]
  abel

theorem emit_rest (hg : Measurable g) (hh : Measurable h)
    (hp : MeasurePreserving (fun z => h z.1 + z.2) (P.prod N) Q) :
    shift (P.map h) (emit ν N g) = emit ν Q g := by
  have hy : Measurable (fun z : κ × F => g z.1 + z.2) := (hg.comp measurable_fst).add measurable_snd
  have hu := (measurePreserving_prodAssoc P ν N).symm MeasurableEquiv.prodAssoc
  have hs := ((MeasurePreserving.id ν).prod hp).comp
    ((measurePreserving_prodAssoc ν P N).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id N)).comp hu))
  unfold shift emit
  erw [Measure.map_prod_map _ _ hh hy,
    Measure.map_map (measurable_fst.add measurable_snd) (hh.prodMap hy),
    ← hs.map_eq,Measure.map_map hy hs.measurable]
  congr 1
  funext z
  exact add_left_comm _ _ _


theorem emit_fst (hf : Measurable f) (G : ι → Space p) (hG : Measurable G)
    (R : Measure (Space p)) [IsProbabilityMeasure R] :
    ((μ.prod (P.prod R)).map (fun z => (f z.1 + z.2.1, G z.1 + z.2.2))).fst =
      emit μ P f := by
  have hm : Measurable (fun z : ι × (E) × Space p => (f z.1 + z.2.1,G z.1 + z.2.2)) :=
    ((hf.comp measurable_fst).add measurable_snd.fst).prodMk
      ((hG.comp measurable_fst).add measurable_snd.snd)
  rw [Measure.fst_map_prodMk hm.fst hm.snd, emit]
  have hp := (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := P) (ν := R))
  erw [← hp.map_eq,Measure.map_map ((hf.comp measurable_fst).add measurable_snd) hp.measurable]
  rfl

end Six.CrossWeak
