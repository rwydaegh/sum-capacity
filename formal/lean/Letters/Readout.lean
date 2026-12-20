import Letters.Receiver
import Letters.Fano

/-! Information in the public list, marks, and normalized observation.
The list and marks have the same law at every transmitted index. -/
noncomputable section

namespace Letters.Readout
open MeasureTheory ProbabilityTheory InformationTheory Real Ensemble Receiver Projection Detection
open scoped ENNReal InnerProductSpace

abbrev Observation (ι E : Type*) := (ι → E) × (ι → ℝ) × E

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def flags (e : E) (x b : ℝ) (ω : Sample ι E) (i : ι) : ℝ := by
  classical
  exact if marked e x b i ω then 0 else 1

def sideData (e : E) (x b : ℝ) (ω : Sample ι E) :=
  (fun i => X (entry i) ω, flags e x b ω)

def observe (e : E) (x b s a : ℝ) (j : ι) (ω : Sample ι E) : Observation ι E :=
  ((sideData e x b ω).1, (sideData e x b ω).2, X privateSlot ω + offset s a j ω)

def passes (e : E) (b : ℝ) (i : ι) : Set (Observation ι E) :=
  {y | y.2.1 i = 1 ∧ b+2 < ⟪direction e (y.1 i), y.2.2⟫_ℝ}

def wins (e : E) (b : ℝ) (j : ι) : Set (Observation ι E) :=
  passes e b j \ ⋃ i : {i : ι // i ≠ j}, passes e b i.1

def correct (e : E) (b : ℝ) : Set (ι × Observation ι E) := {u | u.2 ∈ wins e b u.1}

theorem unique (e : E) (b : ℝ) (y : Observation ι E) :
    Set.Subsingleton {i | (i,y) ∈ correct e b} := by
  intro i hi j hj
  change y ∈ wins e b i at hi
  change y ∈ wins e b j at hj
  by_contra h
  exact hj.2 (Set.mem_iUnion.mpr ⟨⟨i,h⟩,hi.1⟩)

theorem passes_iff (e : E) (x b s a : ℝ) (j i : ι) (ω : Sample ι E) :
    observe e x b s a j ω ∈ passes e b i ↔
      ¬ marked e x b i ω ∧ b+2 < Z e i ω + W e s a j i ω := by
  classical
  by_cases h : marked e x b i ω <;>
    simp [observe, passes, sideData, flags, h, inner_add_right, Z, W, D]

theorem wins_iff (e : E) (x b s a : ℝ) (j : ι) (ω : Sample ι E) :
    observe e x b s a j ω ∈ wins e b j ↔
      Marks.success j (marked e x b) (Z e) (W e s a j) b ω := by
  rw [wins, Set.mem_sdiff, passes_iff]
  constructor
  · intro h
    refine ⟨h.1,fun i hij hm => le_of_not_gt fun hg => h.2 ?_⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,hij⟩,(passes_iff _ _ _ _ _ _ _ _).mpr ⟨hm,hg⟩⟩
  · intro h
    refine ⟨h.1,fun he => ?_⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    obtain ⟨hm,hg⟩ := (passes_iff _ _ _ _ _ _ _ _).mp hi
    exact hg.not_ge (h.2 i i.2 hm)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_observe (e : E) (x b s a : ℝ) (j : ι) :
    Measurable (observe e x b s a j) := by
  classical
  have hf : Measurable (flags (ι := ι) e x b) := by
    refine Measurable.of_eval fun i => ?_
    have hm : MeasurableSet {ω : Sample ι E | marked e x b i ω} := by
      unfold marked Marks.mark
      have hz := measurable_Z e i
      exact measurableSet_lt (measurable_U i) (by fun_prop)
    exact Measurable.ite hm measurable_const measurable_const
  exact (Measurable.of_eval (fun i => measurable_X (entry i))).prodMk
    (hf.prodMk ((measurable_X privateSlot).add ((measurable_const.smul (measurable_X (entry j))).add
      (measurable_const.smul (measurable_X noiseSlot)))))

theorem passes_measurable (e : E) (b : ℝ) (i : ι) : MeasurableSet (passes e b i) :=
  by
    have hu : Measurable (fun y : Observation ι E => y.2.1 i) :=
      (measurable_pi_apply i).comp measurable_snd.fst
    have hv : Measurable (fun y : Observation ι E => y.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hw : Measurable (fun y : Observation ι E => ⟪direction e (y.1 i), y.2.2⟫_ℝ) :=
      ((measurable_direction e).comp hv).inner measurable_snd.snd
    exact (measurableSet_eq_fun hu (measurable_const (a := (1:ℝ)))).inter
      (measurableSet_lt (measurable_const (a := b+2)) hw)

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem correct_measurable (e : E) (b : ℝ) : MeasurableSet (correct (ι := ι) e b) := by
  have he : correct (ι := ι) e b = ⋃ i : ι, {i} ×ˢ wins e b i := by
    ext ⟨j,y⟩
    simp [correct]
  rw [he]
  exact MeasurableSet.iUnion fun i => (measurableSet_singleton i).prod
    ((passes_measurable e b i).diff (MeasurableSet.iUnion fun j => passes_measurable e b j.1))

def joint (ι : Type*) [Fintype ι] [MeasurableSpace ι] (e : E) (x b s a : ℝ) :=
  ((Fano.uniform ι).prod (law ι E)).map (fun p => (p.1, observe e x b s a p.1 p.2))

theorem observation_map (e : E) (x b s a : ℝ) :
    Measurable (fun p : ι × Sample ι E => observe e x b s a p.1 p.2) :=
  measurable_from_prod_countable_right (measurable_observe e x b s a)

instance joint_prob [Nonempty ι] (e : E) (x b s a : ℝ) : IsProbabilityMeasure (joint ι e x b s a) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk (observation_map e x b s a)).aemeasurable).2 inferInstance

theorem uniform_input (e : E) (x b s a : ℝ) : (joint ι e x b s a).fst = Fano.uniform ι := by
  rw [joint, Measure.fst_map_prodMk measurable_fst (observation_map e x b s a)]
  simp

variable [Nonempty ι]

theorem side_independent (e : E) (x b : ℝ) :
    IndepFun Prod.fst (fun p : ι × Sample ι E => sideData e x b p.2)
      ((Fano.uniform ι).prod (law ι E)) := by
  have hm := measurable_observe e x b 0 0 (Classical.arbitrary ι)
  exact indepFun_prod (X := id) (Y := sideData e x b) measurable_id (hm.fst.prodMk hm.snd.fst)

/-- Since the first marginal is uniform, this KL is mutual information. -/
def info (ι : Type*) [Fintype ι] [MeasurableSpace ι] (e : E) (x b s a : ℝ) :=
  (klDiv (joint ι e x b s a) (Fano.reference (joint ι e x b s a))).toReal

theorem average_error (e : E) (x b s a : ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (hu : ∀ j : ι, (law ι E).real (error e x b s a j) ≤ δ) :
    1 - δ ≤ (joint ι e x b s a).real (correct e b) := by
  have hm := correct_measurable (ι := ι) e b
  have hj : (joint ι e x b s a).real (correct e b)ᶜ ≤ δ := by
    rw [Measure.real, joint, Measure.map_apply
      (measurable_fst.prodMk (observation_map e x b s a)) hm.compl,
      Measure.prod_apply ((measurable_fst.prodMk (observation_map e x b s a)) hm.compl)]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hd)
    calc
      _ ≤ ∫⁻ _ : ι, ENNReal.ofReal δ ∂Fano.uniform ι := by
        apply lintegral_mono
        intro j
        have hh : {ω : Sample ι E | (j,observe e x b s a j ω) ∈ (correct e b)ᶜ} =
            error e x b s a j := by
          ext ω
          exact not_congr (wins_iff _ _ _ _ _ _ _)
        change law ι E {ω | (j,observe e x b s a j ω) ∈ (correct e b)ᶜ} ≤ _
        rw [hh, ← ENNReal.ofReal_toReal (measure_ne_top (law ι E) _)]
        exact ENNReal.ofReal_le_ofReal (hu j)
      _ = _ := by simp
  rw [measureReal_compl hm] at hj
  simp only [probReal_univ] at hj
  linarith

theorem information_bounds {e : E} (he : ‖e‖ = 1) {x β s a : ℝ}
    (h : Large β x (Module.finrank ℝ E))
    (hM : (Fintype.card ι : ℝ) = exp x)
    (hs : s = amplitude β x (Module.finrank ℝ E))
    (ha : a^2 ≤ s^2) (ha' : a^2 ≤ 1) :
    x * (1 - 5 / x^2) - 1 ≤ info ι e x (threshold β x) s a ∧
      info ι e x (threshold β x) s a ≤ x := by
  let b := threshold β x
  have hl := Fano.fano_lower (joint ι e x b s a) (correct_measurable e b) (unique e b)
  have hu := Fano.fano_upper (joint ι e x b s a)
  rw [hM,log_exp] at hl hu
  have hj := average_error e x b s a (by positivity)
    (fun j : ι => error_le he j h hM hs ha ha')
  exact ⟨(sub_le_sub (mul_le_mul_of_nonneg_left hj (show 0 ≤ x by linarith [h.size])) le_rfl).trans hl, hu⟩

end Letters.Readout
