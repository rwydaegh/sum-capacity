import Six.SyncJoinDecouple
import Six.FineReading

/-! Reversing the entropy chain rule at the terminal end. The pilot
and the label mean can share a continuous source of randomness. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real FineInformation
open HeatBlocks (gaussian)
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n m : ℕ} {X : Ω → Space n} {Y : Ω → Space m}
  {S P : Fin n → ℝ} {w : ℝ}

theorem readings_fst (hx : Measurable X) (hy : Measurable Y)
    (G : Measure (Space n)) (R : Measure (Space m))
    [IsProbabilityMeasure G] [IsProbabilityMeasure R] :
    (readings μ X Y G R).fst = (μ.prod G).map (side X) := by
  have he := (MeasurePreserving.id μ).prod
    (measurePreserving_fst (μ := G) (ν := R))
  rw [readings, Measure.fst, Measure.map_map measurable_fst (read_meas hx hy),
    ← he.map_eq, Measure.map_map (side_meas hx) he.measurable]
  rfl

omit [IsProbabilityMeasure μ] in
theorem readings_added (hx : Measurable X) (hy : Measurable Y)
    (G : Measure (Space n)) [IsProbabilityMeasure G] (w : ℝ) :
    (readings μ X Y G (normal m w)).map Prod.swap =
      added (μ.prod G) (Y ∘ Prod.fst) (side X) w := by
  have hp := measurePreserving_prodAssoc μ G (normal m w)
  rw [readings, Measure.map_map measurable_swap (read_meas hx hy), ← hp.map_eq,
    Measure.map_map (measurable_swap.comp (read_meas hx hy)) hp.measurable]
  rfl

omit [IsProbabilityMeasure μ] in
theorem entropy_fst (hy : Measurable Y) (G : Measure (Space n)) [IsProbabilityMeasure G] :
    Smoothed.entropy (μ.prod G) (Y ∘ Prod.fst) = Smoothed.entropy μ Y := by
  have he : Smoothed.density (μ.prod G) (Y ∘ Prod.fst) = Smoothed.density μ Y := by
    funext y
    have hm : Measurable (fun ω => GaussianList.pdf 1 (y - Y ω)) :=
      (GaussianList.continuous_pdf 1).measurable.comp (measurable_const.sub hy)
    exact measurePreserving_fst.hasLaw.integral_comp hm.aestronglyMeasurable
  simp only [Smoothed.entropy, he]

omit [MeasurableSpace Ω] in
theorem units_const (Y : Ω → Space m) (w : ℝ) :
    units (fun _ => w) Y = fun ω => (√w)⁻¹ • Y ω := by
  funext ω
  exact FineRotation.diag_const (axes m) _ _

def exitValue (μ : Measure Ω) (X : Ω → Space n) (Y : Ω → Space m)
    (P S : Fin n → ℝ) (w : ℝ) :=
  H μ (join (units S X) (units (fun _ => w) Y)) -
    ∑ i, reference (P i) (S i) (moment μ X i)

/-- The normalized terminal entropy is the conditional information of
the second observation, minus the true pilot divergence. -/
theorem conditional_exit (hx : Measurable X) (hy : Measurable Y)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ)
    (hs : ∀ i, 0 < S i) (hp : ∀ i, 0 < P i + S i) (hw : 0 < w) :
    let ν := μ.prod (gaussian (axes n) S)
    let L := side X
    let W := (fun z : Ω × Space n => (√w)⁻¹ • Y z.1)
    exitValue μ X Y P S w =
      2 * Smoothed.entropyGiven ν L W - m * (1 + log (2*π)) -
        2 * (klDiv (ν.map L) (gaussian (axes n) (fun i => P i + S i))).toReal := by
  intro ν L W
  let G := gaussian (axes n) S
  let J := readings μ X Y G (normal m w)
  let Q := gaussian (axes n) (fun i => P i + S i)
  have hJ : IsProbabilityMeasure J := readings_prob hx hy _ _
  have hQ : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hl : J.fst = ν.map L := readings_fst hx hy G _
  have he := physical hx hy hi hj hs (fun _ => hw) hp
  dsimp only at he
  rw [FineBlock.gaussian_const] at he
  change klDiv J (Q.prod J.snd) ≠ ∞ ∧
    H μ (units (fun _ => w) Y) - 2*(klDiv J (Q.prod J.snd)).toReal =
      exitValue μ X Y P S w at he
  rw [ListIndex.chain] at he
  obtain ⟨hlf,hrf⟩ := ENNReal.add_ne_top.mp he.1
  have hy' : MemLp (Y ∘ Prod.fst) 2 ν := hj.comp_measurePreserving measurePreserving_fst
  have hm : Measurable W := (hy.comp measurable_fst).const_smul (√w)⁻¹
  have hh := added_info ν (hy.comp measurable_fst) (side_meas hx) hw
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp (hy'.const_smul (√w)⁻¹))
  have hs' : ListIndex.info J J.snd = ListIndex.info (added ν (Y ∘ Prod.fst) L w) (ν.map L) := by
    rw [← hl, show added ν (Y ∘ Prod.fst) L w = J.map Prod.swap from
      (readings_added hx hy G w).symm, ListIndex.info, ListIndex.info, Measure.fst_map_swap,
      ← HeatShift.swap J (J.fst.prod J.snd), Measure.prod_swap]
  have ha : (ListIndex.info J J.snd).toReal =
      Smoothed.entropy μ (units (fun _ => w) Y) - Smoothed.entropyGiven ν L W := by
    rw [hs', hh.2, ← entropy_fst (units_meas (fun _ => w) hy) G, units_const]
    rfl
  rw [← he.2, ENNReal.toReal_add hlf hrf, ha, hl, H]
  ring

end Six.SyncJoin
