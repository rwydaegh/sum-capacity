import Six.CrossWeakMove
import Six.CrossWeakRouteBound

/-! # Transport of a pair after a linear change and an independent shift

The weak and high costs are kept separate until after the change of
scale. This retains the squared gain on the weak component.
-/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel MeasureTheory ProbabilityTheory

variable {l m n p : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P Q : Measure (Space l × Space m)}
    {X Y : Ω → Space l × Space m} {K L : ℝ}

local notation "E" => Space l × Space m
local notation "F" => Space n × Space p

theorem Move.map_of_cost (f : E → F) (hf : Measurable f)
    (ha : ∀ x y, f (x+y) = f x + f y)
    (h : ∀ z, ‖(f z).1‖^2 + ‖(f z).2‖^2 ≤ K * ‖z.1‖^2 + L * ‖z.2‖^2)
    (hx : MeasurePreserving X μ P) (hy : MeasurePreserving Y μ Q)
    (hi : Integrable (fun ω => ‖(X ω).1 - (Y ω).1‖^2) μ)
    (hj : Integrable (fun ω => ‖(X ω).2 - (Y ω).2‖^2) μ) :
    Move (P.map f) (Q.map f) (K * (∫ ω, ‖(X ω).1 - (Y ω).1‖^2 ∂μ) +
      L * (∫ ω, ‖(X ω).2 - (Y ω).2‖^2 ∂μ)) := by
  let U := f ∘ X
  let V := f ∘ Y
  have hu : MeasurePreserving U μ (P.map f) := (hf.measurePreserving P).comp hx
  have hv : MeasurePreserving V μ (Q.map f) := (hf.measurePreserving Q).comp hy
  let D := fun ω => K * ‖(X ω).1 - (Y ω).1‖^2 + L * ‖(X ω).2 - (Y ω).2‖^2
  have hd : Integrable D μ := (hi.const_mul K).fun_add (hj.const_mul L)
  have he (ω : Ω) : ‖(U ω).1 - (V ω).1‖^2 + ‖(U ω).2 - (V ω).2‖^2 ≤ D ω := by
    have hh := h (X ω - Y ω)
    have hm : f (X ω - Y ω) = U ω - V ω := by
      rw [eq_sub_iff_add_eq,show V ω = f (Y ω) by rfl,← ha,sub_add_cancel]
      rfl
    rw [hm] at hh
    exact hh
  have h₁ : Integrable (fun ω => ‖(U ω).1 - (V ω).1‖^2) μ := by
    refine hd.mono' ((hu.measurable.fst.sub hv.measurable.fst).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (he ω)
  have h₂ : Integrable (fun ω => ‖(U ω).2 - (V ω).2‖^2) μ := by
    refine hd.mono' ((hu.measurable.snd.sub hv.measurable.snd).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (he ω)
  refine Move.intro μ U V hu hv h₁ h₂ ?_
  rw [← integral_add h₁ h₂]
  refine (integral_mono (h₁.fun_add h₂) hd he).trans_eq ?_
  unfold D
  rw [integral_add (hi.const_mul K) (hj.const_mul L),integral_const_mul,integral_const_mul]

def shift (P N : Measure (E)) := (P.prod N).map (fun z => z.1 + z.2)

theorem Move.shift (h : Move P Q K) (N : Measure (E)) [IsProbabilityMeasure N] :
    Move (CrossWeak.shift P N) (CrossWeak.shift Q N) K := by
  cases h with
  | intro ν U V hu hv hi hj hc =>
    have hp : MeasurePreserving Prod.fst (ν.prod N) ν := measurePreserving_fst
    have ht : Measurable (fun z : (E) × E => z.1 + z.2) := measurable_fst.add measurable_snd
    refine Move.intro (ν.prod N) (fun z => U z.1 + z.2) (fun z => V z.1 + z.2)
      ((ht.measurePreserving _).comp (hu.prod (MeasurePreserving.id N)))
      ((ht.measurePreserving _).comp (hv.prod (MeasurePreserving.id N))) ?_ ?_ ?_
    all_goals simp only [Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]
    · exact hi.comp_fst N
    · exact hj.comp_fst N
    · exact (congrArg₂ (· + ·) (hp.hasLaw.integral_comp hi.aestronglyMeasurable)
        (hp.hasLaw.integral_comp hj.aestronglyMeasurable)).trans_le hc

end Six.CrossWeak
