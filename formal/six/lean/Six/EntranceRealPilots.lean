import Six.ResidualAverage
import Six.EntranceRealRows

/-! The two independent pilot and label selections. We take both pilots
first, then sample the two finite labels with their conditional weights.
Their posterior law for the residual symbols is the product posterior. -/

noncomputable section
namespace Six.EntranceReal.Pilots

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison PilotCharge Finset
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} (x y : Word n) (k : Constants)
    (F : Design x) (G : Design y)
    (s : Labels x k F) (t : Labels y k G)
    (hs : Measurable (fun z => (s z).weight.prob))
    (ht : Measurable (fun z => (t z).weight.prob))
    (hp : Measurable (fun z i => ((s z).post i).prob))
    (hq : Measurable (fun z i => ((t z).post i).prob))

abbrev Point := Space F.dimK × Space G.dimK
abbrev Index := LabelIndex x F × LabelIndex y G
abbrev Side := Point x y F G × Index x y F G
abbrev Letter := Fin F.count × Fin G.count

def weights (z : Point x y F G) := mix (s z.1).weight (t z.2).weight

def post (w : Side x y F G) : Law (Letter x y F G) :=
  mix ((s w.1.1).post w.2.1) ((t w.1.2).post w.2.2)

include hp hq in
theorem post_measurable : Measurable (fun w => (post x y k F G s t w).prob) := by
  refine measurable_from_prod_countable_left fun i => ?_
  exact Measurable.of_eval fun z =>
    ((measurable_pi_apply z.1).comp ((measurable_pi_apply i.1).comp (hp.comp measurable_fst))).mul
      ((measurable_pi_apply z.2).comp ((measurable_pi_apply i.2).comp (hq.comp measurable_snd)))

def kernel (hs : Measurable (fun z => (s z).weight.prob))
    (ht : Measurable (fun z => (t z).weight.prob)) :
    Kernel (Point x y F G) (Index x y F G) where
  toFun z := (weights x y k F G s t z).dist
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Law.dist, Measure.sum_apply _ hA, smul_apply, smul_eq_mul, tsum_fintype]
    exact Finset.measurable_fun_sum _ fun z _ =>
      (((measurable_pi_apply z.1).comp (hs.comp measurable_fst)).mul
        ((measurable_pi_apply z.2).comp (ht.comp measurable_snd))).ennreal_ofReal.mul measurable_const

instance kernel_markov : IsMarkovKernel (kernel x y k F G s t hs ht) where
  isProbabilityMeasure z := inferInstanceAs (IsProbabilityMeasure (weights x y k F G s t z).dist)

def joint := (law x k F).prod (law y k G) ⊗ₘ kernel x y k F G s t hs ht

instance joint_prob : IsProbabilityMeasure (joint x y k F G s t hs ht) := by
  unfold joint
  infer_instance

local notation "Ω₀" => joint x y k F G s t hs ht
local notation "P" => post x y k F G s t

theorem average (f : Side x y F G → ℝ) (hi : Integrable f Ω₀) :
    (∫ w, f w ∂Ω₀) = ∫ z, ∑ i, ∑ j, ((s z.1).weight.prob i * (t z.2).weight.prob j) *
      f (z,(i,j)) ∂(law x k F).prod (law y k G) := by
  rw [joint,Measure.integral_compProd hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [show kernel x y k F G s t hs ht z = (weights x y k F G s t z).dist from rfl,
    Law.integral_dist,Fintype.sum_prod_type]
  rfl

variable (S : Finset (Fin F.dimV)) (V : Letter x y F G → Space F.dimV)

/-- Coarse experiment on the two original labels. -/
def coarse (hp : Measurable (fun z i => ((s z).post i).prob))
    (hq : Measurable (fun z i => ((t z).post i).prob)) :
    Classes (Letter x y F G) (Fin F.dimV) (Space F.dimV) (Side x y F G) where
  e := F.basis
  row i := decide (i ∈ S)
  μ := Ω₀
  prob := inferInstance
  x := V
  q := P
  p := P
  hq := post_measurable x y k F G s t hp hq
  hp := post_measurable x y k F G s t hp hq

end Six.EntranceReal.Pilots
