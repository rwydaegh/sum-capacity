import Six.HotTerminal

/-! The terminal reading and the degraded reading keep the same low marginal. -/

noncomputable section
namespace Six.HotDraw

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real PilotCharge
  Comparison HotAugment HotDegrade CostLow LowShift
open scoped ENNReal ProbabilityTheory

variable {n m l : ℕ}

theorem marginal (μ : Measure (Triple m n l)) [IsProbabilityMeasure μ] (a b c : ℝ) :
    (HotAugment.add μ a b c).snd =
      (μ.snd.prod (normal l c)).map (fun z => z.1+z.2) := by
  have hh := Measure.map_prod_map μ (ν (m := m) (n := n) (l := l) a b c)
    measurable_snd measurable_snd
  rw [← Measure.snd,← Measure.snd,ν,Measure.snd_prod] at hh
  have hm : Measurable (fun z : Space l × Space l => z.1+z.2) :=
    measurable_fst.add measurable_snd
  erw [HotAugment.add,ν,Measure.snd,Measure.map_map measurable_snd
      (measurable_fst.add measurable_snd),hh,
    Measure.map_map hm (measurable_snd.prodMap measurable_snd)]
  rfl

variable (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)
    (F : Space d.dimK ≃ᵐ Space m × Space l) (D : ℝ)

theorem same :
    (replacement x k d s h F D).snd = (terminal x k d s h F D).snd := by
  have he := raw_eq (noises x k d D) (base_meas x k d s h F)
    ((hotTags x k d s h).prod (reference x d))
  change replacement x k d s h F D =
    HotAugment.add (((hotTags x k d s h).prod (reference x d)).map (put (base x k d s F)))
      (D+3-k.θ) (D+2) (D-k.θ) at he
  rw [he,means_put,terminal,kick]
  have hm : Measurable (fun z : (Space m × Space d.dimV) × Space d.dimV =>
      z.1 + (0,z.2)) := by fun_prop
  let : IsProbabilityMeasure (simulate (means x k d s h F) (reference x d)
      (fun z => z.1 + (0,z.2))) :=
    (Measure.isProbabilityMeasure_map_iff (sim_meas (m := l) _ hm).aemeasurable).mpr
      inferInstance
  rw [marginal, marginal, sim_snd _ _ _ hm]

end Six.HotDraw
