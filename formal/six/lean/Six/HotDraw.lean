import Six.HotShift
import Six.HotPartner

/-!
# Sampling the three observations from a pilot label

The random draw contains the high reading, the perturbed mean and the
low reading. Its noise is independent of the paired residuals. The
first marginal is obtained by adding this noise after restoring the
mean. The second uses a Gaussian in place of the residual.
-/

noncomputable section
namespace Six.HotDraw

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs HotShift
open scoped ENNReal ProbabilityTheory

variable {α : Type} [MeasurableSpace α] {m n l : ℕ}

abbrev Triple (m n l : ℕ) := (Space m × Space n) × Space l

def unpack (z : Triple m n l) := (z.1.1,z.1.2,z.2)

theorem unpack_meas : Measurable (unpack (m := m) (n := n) (l := l)) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)

variable (ν : Measure (Triple m n l)) [IsProbabilityMeasure ν]
    {M : α → Triple m n l} (hM : Measurable M)

def draw (_hM : Measurable M) : Kernel α (Space m × Space n × Space l) where
  toFun a := ν.map (fun z => unpack (M a + z))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h := unpack_meas.comp ((_hM.comp measurable_fst).add measurable_snd)
    convert measurable_measure_prodMk_left (ν := ν) (hs.preimage h) using 1
    funext a
    exact Measure.map_apply (unpack_meas.comp (measurable_const.add measurable_id)) hs

instance draw_markov : IsMarkovKernel (draw ν hM) where
  isProbabilityMeasure _ :=
    (Measure.isProbabilityMeasure_map_iff
      (unpack_meas.comp (measurable_const.add measurable_id)).aemeasurable).mpr inferInstance

variable (ρ : Measure (α × Space n)) [IsProbabilityMeasure ρ]

def put (M : α → Triple m n l) (y : α × Space n) :=
  (((M y.1).1.1,(M y.1).1.2+y.2),(M y.1).2)

include hM in
theorem put_meas : Measurable (put M) :=
  ((hM.comp measurable_fst).fst.fst.prodMk
    ((hM.comp measurable_fst).fst.snd.add measurable_snd)).prodMk
      (hM.comp measurable_fst).snd

theorem raw_eq :
    HotShift.raw ρ (draw ν hM) =
      ((ρ.map (put M)).prod ν).map (fun z => z.1 + z.2) := by
  let f (z : (α × Space n) × Space m × Space n × Space l) :=
    ((z.2.1,z.2.2.1 + z.1.2),z.2.2.2)
  have hf : Measurable f :=
    (measurable_snd.fst.prodMk (measurable_snd.snd.fst.add measurable_fst.snd)).prodMk
      measurable_snd.snd.snd
  have hm : Measurable (fun z : (α × Space n) × Triple m n l => put M z.1 + z.2) :=
    ((put_meas hM).comp measurable_fst).add measurable_snd
  rw [NoisyDisclosure.append_map ρ ν (f := fun z => z.1 + z.2) (put_meas hM) (measurable_fst.add measurable_snd)]
  ext s hs
  rw [HotShift.raw,Measure.map_apply hf hs,Measure.compProd_apply (hs.preimage hf),
    Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm)]
  refine lintegral_congr fun y => ?_
  change (ν.map (fun z => unpack (M y.1 + z))) {u | f (y,u) ∈ s} = _
  have hy : Measurable (fun z : Triple m n l => unpack (M y.1 + z)) :=
    unpack_meas.comp (measurable_const.add measurable_id)
  have ht : MeasurableSet {u | f (y,u) ∈ s} :=
    hs.preimage (hf.comp (measurable_const.prodMk measurable_id))
  rw [Measure.map_apply hy ht]
  congr 1
  ext z
  change (((M y.1).1.1 + z.1.1,(M y.1).1.2 + z.1.2 + y.2),(M y.1).2 + z.2) ∈ s ↔
    (((M y.1).1.1 + z.1.1,(M y.1).1.2 + y.2 + z.1.2),(M y.1).2 + z.2) ∈ s
  rw [add_right_comm (M y.1).1.2]

end Six.HotDraw
