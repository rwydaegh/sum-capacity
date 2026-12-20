import Six.HotDegrade

/-!
# The terminal divergence of the common low coordinates

The first two readings use the pilot outside L and the class mean,
both at heat D. The last reading adds heat D minus θ to the pilot
on L. This is the observation used in the terminal comparison.
-/

noncomputable section
namespace Six.HotDraw

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real PilotCharge
  Comparison HotAugment HotDegrade CostLow
open scoped ENNReal ProbabilityTheory

variable {n m l : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    {v : Reference} {i j : Row} (h : Record x k d s v i j)
    (F : Space d.dimK ≃ᵐ Space m × Space l) (D : ℝ)

def means := (hotTags x k d s h).map (base x k d s F)

instance means_prob : IsProbabilityMeasure (means x k d s h F) :=
  (Measure.isProbabilityMeasure_map_iff (base_meas x k d s h F).aemeasurable).mpr inferInstance

def terminal := HotAugment.add (means x k d s h F) D D (D-k.θ)

instance terminal_prob : IsProbabilityMeasure (terminal x k d s h F D) := by
  unfold terminal
  infer_instance

theorem means_put :
    ((hotTags x k d s h).prod (reference x d)).map (put (base x k d s F)) =
      kick (means x k d s h F) (reference x d) (fun z => (0,z)) := by
  have hm : Measurable (fun z : Triple m d.dimV l × Space d.dimV =>
      z.1 + ((0,z.2),0)) := by fun_prop
  rw [map_eq, means, NoisyDisclosure.append_map _ _ (base_meas x k d s h F) hm]
  congr 1
  funext z
  exact Prod.ext (Prod.ext (_root_.add_zero _).symm rfl) (_root_.add_zero _).symm

theorem terminal_bound (hD : 1 ≤ D) (q : ℝ) :
    divergence (replacement x k d s h F D) q ≤ divergence (terminal x k d s h F D) q := by
  have ha : 0 ≤ 3-k.θ := by linarith only [k.θ_le]
  have hb : 0 ≤ D := by linarith
  have hc : 0 ≤ D-k.θ := sub_nonneg.mpr (k.θ_le.trans hD)
  have he := raw_eq (noises x k d D) (base_meas x k d s h F)
    ((hotTags x k d s h).prod (reference x d))
  change replacement x k d s h F D =
    HotAugment.add (((hotTags x k d s h).prod (reference x d)).map (put (base x k d s F)))
      (D+3-k.θ) (D+2) (D-k.θ) at he
  have hm : Measurable (fun z : Space d.dimV => ((0 : Space m),z)) :=
    measurable_const.prodMk measurable_id
  rw [he,means_put,commute _ _ _ hm]
  refine (decrease _ _ _ hm q).trans ?_
  have hh := side (terminal x k d s h F D) (3-k.θ) 2 q
  rw [terminal,add_add _ hb hb hc ha zero_le_two le_rfl,← add_sub_assoc,
    _root_.add_zero] at hh
  exact hh

end Six.HotDraw
