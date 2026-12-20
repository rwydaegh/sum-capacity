import Six.SyncJoinPair
import Six.SyncJoinKL

/-! The reference in the first block may vary by coordinate. In the
second block the comparison uses the actual law of the noisy reading.
The second-block marginal KL cancels exactly, including its power term. -/

noncomputable section
namespace Six.SyncJoin

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  HeatBlocks Real Finset
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n m : ℕ} {X : Ω → Space n} {Y : Ω → Space m}

def join (X : Ω → Space n) (Y : Ω → Space m) (ω : Ω) := stack (X ω) (Y ω)

theorem join_meas (hx : Measurable X) (hy : Measurable Y) : Measurable (join X Y) :=
  (pack n m).measurable.comp (hx.prodMk hy)

omit [IsProbabilityMeasure μ] in
theorem join_lp (hx : Measurable X) (hy : Measurable Y)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ) : MemLp (join X Y) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (join_meas hx hy).aestronglyMeasurable]
  simp only [join, stack_sq]
  exact ((memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hi).add
    ((memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mp hj)

def readings (μ : Measure Ω) (X : Ω → Space n) (Y : Ω → Space m)
    (G : Measure (Space n)) (R : Measure (Space m)) :=
  (μ.prod (G.prod R)).map (fun p => (X p.1 + p.2.1, Y p.1 + p.2.2))

theorem read_meas (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun p : Ω × Space n × Space m => (X p.1 + p.2.1, Y p.1 + p.2.2)) :=
  ((hx.comp measurable_fst).add measurable_snd.fst).prodMk
    ((hy.comp measurable_fst).add measurable_snd.snd)

theorem readings_prob (hx : Measurable X) (hy : Measurable Y)
    (G : Measure (Space n)) (R : Measure (Space m))
    [IsProbabilityMeasure G] [IsProbabilityMeasure R] :
    IsProbabilityMeasure (readings μ X Y G R) :=
  (Measure.isProbabilityMeasure_map_iff (read_meas hx hy).aemeasurable).mpr inferInstance

def pair (μ : Measure Ω) (X : Ω → Space n) (Y : Ω → Space m) :=
  readings μ X Y (stdGaussian (Space n)) (stdGaussian (Space m))

theorem pack_pair (hx : Measurable X) (hy : Measurable Y) :
    (pair μ X Y).map (pack n m) = law μ (join X Y) := by
  have hp : MeasurePreserving (pack n m)
      ((stdGaussian (Space n)).prod (stdGaussian (Space m))) (stdGaussian (Space (n+m))) :=
    ⟨(pack n m).measurable, pack_std n m⟩
  have he := (MeasurePreserving.id μ).prod hp
  rw [pair, readings, Measure.map_map (pack n m).measurable (read_meas hx hy),
    law, ← he.map_eq, Measure.map_map
      (show Measurable (fun p : Ω × Space (n+m) => join X Y p.1 + p.2) from
        ((join_meas hx hy).comp measurable_fst).add measurable_snd) he.measurable]
  exact congrArg (Measure.map · _) (funext fun p => stack_add (X p.1) p.2.1 (Y p.1) p.2.2)

theorem pair_snd (hx : Measurable X) (hy : Measurable Y) : (pair μ X Y).snd = law μ Y := by
  have he := (MeasurePreserving.id μ).prod
    (measurePreserving_snd (μ := stdGaussian (Space n)) (ν := stdGaussian (Space m)))
  rw [pair, readings, Measure.snd, Measure.map_map measurable_snd (read_meas hx hy),
    law, ← he.map_eq, Measure.map_map (show Measurable (fun p : Ω × Space m => Y p.1 + p.2) from
      (hy.comp measurable_fst).add measurable_snd) he.measurable]
  rfl

theorem chain (J : Measure (Space n × Space m)) [IsProbabilityMeasure J]
    (Q : Measure (Space n)) (R : Measure (Space m))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    klDiv J (Q.prod R) = klDiv J.snd R + klDiv J (Q.prod J.snd) := by
  rw [← HeatShift.swap J (Q.prod J.snd), ← HeatShift.swap J (Q.prod R), Measure.prod_swap,
    Measure.prod_swap, ListIndex.chain (J.map Prod.swap) R Q]
  unfold ListIndex.info
  rw [Measure.fst_map_swap]

/-- Joint entropy less the first-block Gaussian cross entropy in
noise-one coordinates. Both means may be nonzero. -/
theorem psi (hx : Measurable X) (hy : Measurable Y)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ)
    {B : Fin n → ℝ} (hb : ∀ i, 0 < B i) :
    let D := klDiv (pair μ X Y) ((gaussian (axes n) B).prod (law μ Y))
    D ≠ ∞ ∧ H μ Y - 2*D.toReal =
      H μ (join X Y) - ∑ i, price (B i) (moment μ X i) := by
  intro D
  let C := fun _ : Fin m => (1 : ℝ)
  have hc : ∀ i, 0 < C i := fun _ => one_pos
  have hp : ∀ i, 0 < cat B C i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [cat_left]; exact hb j
    · rw [cat_right]; exact hc j
  have hprob : IsProbabilityMeasure (pair μ X Y) := readings_prob hx hy _ _
  have hkl := kl_rearrange (pair μ X Y) ((gaussian (axes n) B).prod (gaussian (axes m) C))
    (pack n m)
  rw [pack_pair hx hy, pack_gaussian, chain, pair_snd hx hy] at hkl
  obtain ⟨hf,ha⟩ := diagonal_kl (join_meas hx hy) (join_lp hx hy hi hj) hp
  obtain ⟨hg,hs⟩ := diagonal_kl hy hj hc
  change klDiv (law μ Y) (gaussian (basis m) C) + D =
    klDiv (law μ (join X Y)) (gaussian (basis (n+m)) (cat B C)) at hkl
  rw [← hkl] at hf ha
  have hd := (ENNReal.add_ne_top.mp hf).2
  rw [ENNReal.toReal_add hg hd, Fin.sum_univ_add] at ha
  have hl (i : Fin n) : moment μ (join X Y) (Fin.castAdd m i) = moment μ X i := by
    simp only [moment, join, stack_left]
  have hr (i : Fin m) : moment μ (join X Y) (Fin.natAdd n i) = moment μ Y i := by
    simp only [moment, join, stack_right]
  simp only [cat_left, cat_right, hl, hr] at ha
  exact ⟨hd, by linarith only [ha,hs]⟩

end Six.SyncJoin
