import Six.LabelSelection
import Six.Bayes
import Letters.Sender

/-! A maximizing finite label can be sampled after observing a pilot
and the letter. The normalized joint masses specify a Markov kernel
even when the conditional prior vanishes on part of the alphabet. -/

noncomputable section
namespace Six.Label
open Letters Letters.Entropy MeasureTheory ProbabilityTheory Finset

variable {ι α : Type} [Fintype ι] [Fintype α] {p : Law ι}

def Split.draw (s : Split p α) (i : ι) : Law α :=
  if p.prob i = 0 then s.weight else s.forward i

theorem Split.draw_joint (s : Split p α) (i : ι) (a : α) :
    p.prob i * (s.draw i).prob a = s.weight.prob a * (s.post a).prob i := by
  rw [← s.forward_joint]
  unfold draw
  split
  next h => rw [h, zero_mul, zero_mul]
  next => rfl

theorem Split.draw_prob (s : Split p α) (i : ι) (a : α) :
    (s.draw i).prob a =
      if p.prob i = 0 then s.weight.prob a
      else s.weight.prob a * (s.post a).prob i / p.prob i := by
  split
  next h => simp [draw, h]
  next h => exact (eq_div_iff h).mpr ((mul_comm _ _).trans (s.draw_joint i a))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Ω → Law ι}
    (s : ∀ ω, Split (P ω) α)
    (hp : Measurable (fun ω => (P ω).prob))
    (hw : Measurable (fun ω => (s ω).weight.prob))
    (hq : Measurable (fun ω a => ((s ω).post a).prob))

include hp hw hq in
theorem measurable_draw (i : ι) (a : α) :
    Measurable (fun ω => ((s ω).draw i).prob a) := by
  simp_rw [Split.draw_prob]
  have hi := (measurable_pi_apply i).comp hp
  have ha := (measurable_pi_apply a).comp hw
  have hai := (measurable_pi_apply i).comp ((measurable_pi_apply a).comp hq)
  exact Measurable.ite (measurableSet_eq_fun hi measurable_const) ha ((ha.mul hai).div hi)

section Kernel
variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace α]

def drawKernel (hp : Measurable (fun ω => (P ω).prob))
    (hw : Measurable (fun ω => (s ω).weight.prob))
    (hq : Measurable (fun ω a => ((s ω).post a).prob)) :
    Kernel (Ω × ι) α where
  toFun z := ((s z.1).draw z.2).dist
  measurable' := by
    refine measurable_from_prod_countable_left fun i => ?_
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Law.dist, Measure.sum_apply _ hA, smul_apply, smul_eq_mul, tsum_fintype]
    exact Finset.measurable_fun_sum _ fun a _ =>
      (measurable_draw s hp hw hq i a).ennreal_ofReal.mul measurable_const

instance drawKernel_markov : IsMarkovKernel (drawKernel s hp hw hq) where
  isProbabilityMeasure z := inferInstanceAs (IsProbabilityMeasure ((s z.1).draw z.2).dist)

variable [MeasurableSingletonClass α]

theorem drawKernel_joint (ω : Ω) (i : ι) (a : α) :
    (P ω).prob i * ((drawKernel s hp hw hq) (ω,i) {a}).toReal =
      (s ω).weight.prob a * ((s ω).post a).prob i := by
  change _ * (((s ω).draw i).dist {a}).toReal = _
  rw [← (s ω).draw_joint]
  have hm (r : Law α) : r.dist {a} = ENNReal.ofReal (r.prob a) := by
    simp only [Law.dist, Measure.sum_apply _ (measurableSet_singleton a),
      smul_apply, smul_eq_mul, tsum_fintype]
    rw [sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hm, ENNReal.toReal_ofReal (((s ω).draw i).nonneg a)]

end Kernel

section Pilot
open InformationDerivative

variable {κ : Type} [Fintype κ] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [DecidableEq ι]

/-- The pilot is z k plus standard Gaussian noise and the letter is v k.
Several indices k can correspond to the same letter. -/
def pilotPrior (p : Law κ) (z : κ → F) (v : κ → ι) (y : F) : Law ι where
  prob i := ∑ k, if v k = i then post p z y k else 0
  nonneg i := sum_nonneg fun k _ => by
    split
    · exact post_nonneg p z y k
    · exact le_rfl
  total := by
    rw [sum_comm]
    simp [post_sum]

theorem pilotPrior_joint (p : Law κ) (z : κ → F) (v : κ → ι) (y : F) (i : ι) :
    pdf p z y * (pilotPrior p z v y).prob i = ∑ k, if v k = i then atom p z k y else 0 := by
  simp only [pilotPrior, mul_sum, mul_ite, mul_zero, pdf_post]

theorem pilotPrior_continuous (p : Law κ) (z : κ → F) (v : κ → ι) :
    Continuous (fun y => (pilotPrior p z v y).prob) := by
  have ha (k : κ) : Continuous (atom p z k) := by unfold atom Score.component; fun_prop
  have hd : Continuous (pdf p z) := continuous_finsetSum _ fun k _ => ha k
  refine continuous_pi fun i => continuous_finsetSum _ fun k _ => ?_
  by_cases hk : v k = i
  · simp only [ite_eq_left hk]
    exact (ha k).div hd fun y => (pdf_pos _ _ _).ne'
  · simp only [ite_eq_right hk]
    exact continuous_const

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- A fixed finite label alphabet for all values of the continuous pilot.
The final identity specifies the joint density of the letter, pilot and
label in the original experiment. -/
theorem exists_pilot_label (p : Law κ) (z : κ → F) (v : κ → ι)
    (x : ι → E) (c : ℝ) :
    ∃ (s : ∀ y, Split (pilotPrior p z v y) (Fin (Fintype.card ι + 1)))
      (K : Kernel (F × ι) (Fin (Fintype.card ι + 1))),
      IsMarkovKernel K ∧ Measurable (fun y => (s y).weight.prob) ∧
      Measurable (fun y a => ((s y).post a).prob) ∧
      (∀ y, (s y).Optimal x c) ∧
      (∀ y a, 0 < (s y).weight.prob a → NoGain x c ((s y).post a)) ∧
      ∀ y i a, (∑ k, if v k = i then atom p z k y else 0) * (K (y,i) {a}).toReal =
        pdf p z y * ((s y).weight.prob a * ((s y).post a).prob i) := by
  have hm := (pilotPrior_continuous p z v).measurable
  obtain ⟨S, hW, hQ, hO, hN⟩ := exists_measurable_optimal x c (pilotPrior p z v) hm
  refine ⟨S, drawKernel S hm hW hQ, inferInstance, hW, hQ, hO, hN, ?_⟩
  intro y i a
  rw [← pilotPrior_joint p z v y i, mul_assoc, drawKernel_joint]

end Pilot
end Six.Label
