import Six.LowJoin

/-!
# Changing one part of a side observation

Keep the first coordinate and couple the second to another signal.
Add Gaussian noise to the second coordinate only. The increase of
mutual information is bounded by the cost of the coupling in noise units.
-/

noncomputable section
namespace Six.LowShift

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs CostLow
open scoped ENNReal ProbabilityTheory

variable {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B] {m n : ℕ}

private theorem keep (Q : Measure (B × Space n)) (R : Measure (Space m)) (ν : Measure (Space n))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [IsProbabilityMeasure ν] :
    ((Q.prod R).prod ν).map (fun z => ((z.1.1.1,z.1.1.2 + z.2),z.1.2)) =
      ((Q.prod ν).map (fun z => (z.1.1,z.1.2 + z.2))).prod R := by
  have he : MeasurePreserving
      (fun z : ((B × Space n) × Space m) × Space n => ((z.1.1,z.2),z.1.2))
      ((Q.prod R).prod ν) ((Q.prod ν).prod R) :=
    ((measurePreserving_prodAssoc Q ν R).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id Q).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc Q R ν))
  have hm : Measurable (fun z : (B × Space n) × Space n => (z.1.1,z.1.2 + z.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
  have h := Measure.map_prod_map (Q.prod ν) R hm measurable_id
  rw [Measure.map_id] at h
  rw [h, ← he.map_eq, Measure.map_map (hm.prodMap measurable_id) he.measurable]
  rfl

variable (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → B} {X Y : Ω → Space n} {U : Ω → Space m} {t : ℝ}

def read (Z : Ω → B) (X : Ω → Space n) (U : Ω → Space m) (t : ℝ) :=
  (μ.prod (normal n t)).map (fun z => ((Z z.1,X z.1 + z.2),U z.1))

omit [IsProbabilityMeasure μ] in
theorem read_snd (hz : Measurable Z) (hx : Measurable X) (hu : Measurable U) (t : ℝ) :
    (read μ Z X U t).snd = μ.map U := by
  rw [read,Measure.snd_map_prodMk (by fun_prop) (by fun_prop)]
  change (μ.prod (normal n t)).map (U ∘ Prod.fst) = _
  rw [← Measure.map_map hu measurable_fst, ← Measure.fst,Measure.fst_prod]

theorem bound (hz : Measurable Z) (hx : Measurable X) (hy : Measurable Y)
    (hu : Measurable U) (ht : 0 < t)
    (hi : Integrable (fun ω => ‖Y ω - X ω‖^2) μ) :
    info (read μ Z Y U t) ≤ info (μ.map (fun ω => ((Z ω,X ω),U ω))) +
      ENNReal.ofReal ((∫ ω, ‖Y ω - X ω‖^2 ∂μ)/(2*t)) := by
  let Q := μ.map (fun ω => (Z ω,X ω))
  let R := μ.map U
  let ν := normal n t
  let ρ := read μ Z Y U t
  let P := (Q.prod ν).map (fun z => (z.1.1,z.1.2+z.2))
  have hm : Measurable (fun z : ((B × Space n) × Space m) × Space n =>
      ((z.1.1.1,z.1.1.2 + z.2),z.1.2)) := by fun_prop
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hz.prodMk hx).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let : IsProbabilityMeasure ρ := by
    unfold ρ read
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine (HeatShift.information_le ρ P).trans ?_
  have h := (klDiv_map_le _ _ hm).trans (HeatShift.coupled_normal μ (Q.prod R)
    ((hz.prodMk hx).prodMk hu) (hy.sub hx) ht hi)
  rw [keep, Measure.map_map hm (by fun_prop)] at h
  rw [show ρ.snd = R from read_snd μ hz hy hu t,CostLow.info,
    Measure.fst_map_prodMk (hz.prodMk hx) hu, Measure.snd_map_prodMk (hz.prodMk hx) hu]
  simpa only [ρ,read,P,ν,Function.comp_def,Pi.sub_apply,← add_assoc,add_sub_cancel] using h

section Generate

variable {A Ξ G : Type} [MeasurableSpace A] [MeasurableSpace Ξ] [MeasurableSpace G]
  (S : Measure (A × Space m)) [IsProbabilityMeasure S]
  (ν : Measure Ξ) [IsProbabilityMeasure ν] (g : A × Ξ → G)

def simulate := (S.prod ν).map (fun z => (g (z.1.1,z.2),z.1.2))

omit [IsProbabilityMeasure S] [IsProbabilityMeasure ν] in
theorem sim_meas (hg : Measurable g) :
    Measurable (fun z : (A × Space m) × Ξ => (g (z.1.1,z.2),z.1.2)) :=
  (hg.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd

omit [IsProbabilityMeasure S] in
theorem sim_snd (hg : Measurable g) :
    (simulate S ν g).snd = S.snd := by
  rw [simulate, Measure.snd, Measure.map_map measurable_snd (sim_meas (m := m) g hg)]
  change (S.prod ν).map (Prod.snd ∘ Prod.fst) = S.snd
  rw [← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, Measure.fst_prod]
  rfl

theorem data_processing (hg : Measurable g) :
    info (simulate S ν g) ≤ info S := by
  let T (z : (A × Space m) × Ξ) := (g (z.1.1,z.2),z.1.2)
  have ht := sim_meas (m := m) g hg
  have hf : (simulate S ν g).fst = (S.fst.prod ν).map g := by
    have hh := Measure.map_prod_map S ν measurable_fst measurable_id
    rw [Measure.map_id] at hh
    rw [simulate, Measure.fst, Measure.map_map measurable_fst ht, Measure.fst, hh,
      Measure.map_map hg (measurable_fst.prodMap measurable_id)]
    rfl
  have he : ((S.fst.prod S.snd).prod ν).map T = (simulate S ν g).fst.prod S.snd := by
    rw [hf]
    have hp : MeasurePreserving
        (fun z : (A × Space m) × Ξ => ((z.1.1,z.2),z.1.2))
        ((S.fst.prod S.snd).prod ν) ((S.fst.prod ν).prod S.snd) :=
      (measurePreserving_prodAssoc S.fst ν S.snd).symm.comp
        (((MeasurePreserving.id S.fst).prod Measure.measurePreserving_swap).comp
          (measurePreserving_prodAssoc S.fst S.snd ν))
    exact (((hg.measurePreserving (S.fst.prod ν)).prod (MeasurePreserving.id S.snd)).comp hp).map_eq
  have hh := klDiv_map_le (S.prod ν) ((S.fst.prod S.snd).prod ν) (show Measurable T from ht)
  rw [he] at hh
  unfold info
  rw [sim_snd S ν g hg]
  refine hh.trans_eq ?_
  simpa only [Measure.compProd_const] using klDiv_compProd_left S (S.fst.prod S.snd)
    (Kernel.const (A × Space m) ν)

end Generate

end Six.LowShift
