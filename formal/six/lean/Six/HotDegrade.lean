import Six.HotJoin
import Six.LowShift

/-! # Noising only the side information in a triple

An independent addition to either of the first two blocks can
only decrease the divergence from an independent low Gaussian.
The operation commutes with the three noise increments.
-/

noncomputable section
namespace Six.HotDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs
  HotAugment HotDraw LowShift CostLow
open scoped ENNReal

variable {m n l : ℕ} (μ : Measure (Triple m n l)) [IsProbabilityMeasure μ]
    {A : Type} [MeasurableSpace A] (ρ : Measure A) [IsProbabilityMeasure ρ]
    (F : A → Space m × Space n)

def kick := simulate μ ρ (fun z => z.1 + F z.2)

theorem decrease (hF : Measurable F) (q : ℝ) :
    divergence (kick μ ρ F) q ≤ divergence μ q := by
  have hh : Measurable (fun z : (Space m × Space n) × A => z.1 + F z.2) :=
    measurable_fst.add (hF.comp measurable_snd)
  let : IsProbabilityMeasure (kick μ ρ F) :=
    (Measure.isProbabilityMeasure_map_iff (sim_meas (m := l) _ hh).aemeasurable).mpr
      inferInstance
  rw [CostLow.split, CostLow.split, kick, sim_snd μ ρ _ hh]
  exact add_le_add le_rfl (data_processing μ ρ _ hh)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem map_eq :
    kick μ ρ F = (μ.prod ρ).map (fun z => z.1 + (F z.2,0)) := by
  unfold kick simulate
  congr 1
  funext z
  exact Prod.ext rfl (_root_.add_zero _).symm

theorem commute (hF : Measurable F) (a b c : ℝ) :
    HotAugment.add (kick μ ρ F) a b c =
      kick (HotAugment.add μ a b c) ρ F := by
  let ξ := ν (m := m) (n := n) (l := l) a b c
  have hp : MeasurePreserving
      (fun z : (Triple m n l × A) × Triple m n l => ((z.1.1,z.2),z.1.2))
      ((μ.prod ρ).prod ξ) ((μ.prod ξ).prod ρ) :=
    ((measurePreserving_prodAssoc μ ξ ρ).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ ρ ξ))
  have hm : Measurable (fun z : Triple m n l × A => z.1 + (F z.2,0)) :=
    measurable_fst.add ((hF.comp measurable_snd).prodMk measurable_const)
  rw [map_eq,map_eq,HotAugment.add,HotAugment.add,
    NoisyDisclosure.append_map (μ.prod ρ) ξ (f := fun z => z.1+z.2) hm (measurable_fst.add measurable_snd),
    NoisyDisclosure.append_map (μ.prod ξ) ρ (H := fun z => z.1+z.2) (measurable_fst.add measurable_snd) hm]
  erw [← hp.map_eq,Measure.map_map (by fun_prop) hp.measurable]
  congr 1
  funext z
  exact add_right_comm _ _ _

theorem side (a b : ℝ) (q : ℝ) :
    divergence (HotAugment.add μ a b 0) q ≤ divergence μ q := by
  let ρ := (normal m a).prod (normal n b)
  have he : ν (m := m) (n := n) (l := l) a b 0 =
      ρ.map (fun z => (z,0)) := by
    rw [ν,normal_zero,Measure.prod_dirac]
  have hm : Measurable (fun z : Space m × Space n => (z,(0 : Space l))) :=
    measurable_id.prodMk measurable_const
  have hh := Measure.map_prod_map μ ρ measurable_id hm
  rw [Measure.map_id] at hh
  erw [HotAugment.add,he,hh,Measure.map_map (measurable_fst.add measurable_snd)
    (measurable_id.prodMap hm)]
  exact (congrArg (fun σ => divergence σ q) (map_eq μ ρ id).symm).trans_le
    (decrease μ ρ id measurable_id q)

end Six.HotDegrade
