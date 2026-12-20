import Six.MeanDegradeScale
import Six.MeanDegradeProcess

/-! Transform the three-block terminal reading by undoing the scale of
the mean and then adding three independent Gaussian increments. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Concatenation CostLow HotDraw HeatBlocks
open scoped ENNReal

variable {m n l : ℕ} {κ : Type} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (Space n)) (r : κ → ℝ)
    {H D θ p : ℝ}

def scaled (z : Triple m n l) : Triple m n l :=
  ((z.1.1,inverseRoot e r z.1.2),z.2)

theorem scaled_meas : Measurable (scaled (m := m) (l := l) e r) :=
  (measurable_fst.fst.prodMk
    ((inverseRoot e r).continuous.measurable.comp measurable_fst.snd)).prodMk measurable_snd

def excess (D H : ℝ) := HeatBlocks.gaussian e (fun i => D-H*r i)

instance excess_probability (D H : ℝ) : IsProbabilityMeasure (excess e r D H) := by
  unfold excess
  infer_instance

theorem restore_noise (hr : ∀ i, 0 < r i) (hH : 0 ≤ H) (hD : ∀ i, H ≤ D/r i) :
    MeasurePreserving (fun z : Space n × Space n => rootMap e r z.1 + z.2)
      ((normal n H).prod (excess e r D H)) (normal n D) := by
  have ha (i : κ) := mul_nonneg hH (hr i).le
  have hb (i : κ) := sub_nonneg.mpr ((le_div_iff₀ (hr i)).mp (hD i))
  have hg := (FineBlock.gaussian_add e _ _ ha hb).comp
    ((unscale_noise e r hr H).prod (MeasurePreserving.id (excess e r D H)))
  rw [show (fun i => H*r i + (D-H*r i)) = fun _ => D by funext i; ring,
    FineBlock.gaussian_const] at hg
  exact hg

def extraSide (D H : ℝ) := (normal m (D-H)).prod (excess e r D H)

instance extra_probability (D H : ℝ) : IsProbabilityMeasure (extraSide (m := m) e r D H) := by
  unfold extraSide
  infer_instance

def undo (z : (Space m × Space n) × Space m × Space n) :=
  (z.1.1 + z.2.1, rootMap e r z.1.2 + z.2.2)

theorem undo_meas : Measurable (undo (m := m) e r) :=
  (measurable_fst.fst.add measurable_snd.fst).prodMk
    (((rootMap e r).continuous.measurable.comp measurable_fst.snd).add measurable_snd.snd)

def restore (z : Triple m n l × Triple m n l) :=
  (undo e r (z.1.1,z.2.1),z.1.2+z.2.2)

theorem restore_meas : Measurable (restore (m := m) (l := l) e r) :=
  ((undo_meas e r).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (measurable_fst.snd.add measurable_snd.snd)

theorem noise (hr : ∀ i, 0 < r i) (hH : 0 ≤ H) (ha : H ≤ D)
    (hc : H ≤ D-θ) (hD : ∀ i, H ≤ D/r i) :
    MeasurePreserving (restore (m := m) (l := l) e r)
      ((HotAugment.ν H H H).prod ((extraSide e r D H).prod (normal l (D-θ-H))))
      (HotAugment.ν D D (D-θ)) := by
  have hx := HotAugment.normal_add m hH (sub_nonneg.mpr ha)
  have hy := restore_noise e r hr hH hD
  have hz := HotAugment.normal_add l hH (sub_nonneg.mpr hc)
  rw [add_sub_cancel] at hx hz
  have hs : MeasurePreserving (undo e r)
      (((normal m H).prod (normal n H)).prod (extraSide (m := m) e r D H))
      ((normal m D).prod (normal n D)) :=
    (hx.prod hy).comp (regroup_law (normal m H) (normal n H) (normal m (D-H)) (excess e r D H))
  exact (hs.prod hz).comp (regroup_law _ _ _ _)

variable (μ : Measure (Triple m n l)) [IsProbabilityMeasure μ]

instance scaled_probability : IsProbabilityMeasure (μ.map (scaled e r)) :=
  (Measure.isProbabilityMeasure_map_iff (scaled_meas e r).aemeasurable).mpr inferInstance

theorem restore_law (hr : ∀ i, 0 < r i) (hH : 0 ≤ H) (ha : H ≤ D)
    (hc : H ≤ D-θ) (hD : ∀ i, H ≤ D/r i) :
    ((HotAugment.add (μ.map (scaled e r)) H H H).prod
      ((extraSide e r D H).prod (normal l (D-θ-H)))).map (restore e r) =
      HotAugment.add μ D D (D-θ) := by
  let ξ := HotAugment.ν (m := m) (n := n) (l := l) H H H
  let ρ := (extraSide (m := m) e r D H).prod (normal l (D-θ-H))
  have hp := ((MeasurePreserving.id μ).prod (noise e r hr hH ha hc hD)).comp
    (measurePreserving_prodAssoc μ ξ ρ)
  have hm : Measurable (fun z : Triple m n l × Triple m n l => z.1+z.2) :=
    measurable_fst.add measurable_snd
  have hs := scaled_meas (m := m) (l := l) e r
  have hf : Measurable (fun z : Triple m n l × Triple m n l => scaled e r z.1 + z.2) :=
    (hs.comp measurable_fst).add measurable_snd
  rw [HotAugment.add,NoisyDisclosure.append_map μ ξ hs hm,
    NoisyDisclosure.append_map (μ.prod ξ) ρ hf (restore_meas e r),
    HotAugment.add, ← hp.map_eq, Measure.map_map hm hp.measurable]
  congr 1
  funext z
  refine Prod.ext (Prod.ext (add_assoc _ _ _) ?_) (add_assoc _ _ _)
  change rootMap e r (inverseRoot e r z.1.1.1.2 + z.1.2.1.2) + z.2.1.2 =
    z.1.1.1.2 + (rootMap e r z.1.2.1.2 + z.2.1.2)
  rw [map_add, rootMap_inv e r hr, add_assoc]

theorem hot (hr : ∀ i, 0 < r i) (hH : 0 < H) (hp : 0 < p+θ+H) (ha : H ≤ D)
    (hc : H ≤ D-θ) (hD : ∀ i, H ≤ D/r i)
    (hi : Integrable (fun z => ‖z.2‖^2) μ) :
    2 * (divergence (HotAugment.add μ D D (D-θ)) (p+D)).toReal ≤
      2 * (divergence (HotAugment.add (μ.map (scaled e r)) H H H) (p+θ+H)).toReal := by
  have hI : Integrable (fun z => ‖z.2‖^2) (μ.map (scaled e r)) := by
    rw [integrable_map_measure (by fun_prop) (scaled_meas e r).aemeasurable]
    exact hi
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (finite _ hI hH hp) ?_) zero_le_two
  rw [← restore_law e r μ hr hH.le ha hc hD,
    show p+D = p+θ+H + (D-θ-H) by ring]
  exact process _ (extraSide e r D H) (undo_meas e r) hp.le (sub_nonneg.mpr hc)

end Six.MeanDegrade
