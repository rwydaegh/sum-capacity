import Six.Basic
import Six.HeatShift

/-! Coupled Gaussian continuation for mutual information. The second
reading may be perturbed with knowledge of the label. Compare both joint
laws to the same product reference and drop the output divergence. -/
noncomputable section

namespace Six.FineInformation

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs
open scoped ENNReal

variable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] {n : ℕ}

def joint (μ : Measure Ω) (X : Ω → Space n) (L : Ω → α) : Measure (Space n × α) :=
  μ.map (fun ω => (X ω, L ω))

def added (μ : Measure Ω) (Y : Ω → Space n) (L : Ω → α) (h : ℝ) :
    Measure (Space n × α) :=
  (μ.prod (normal n h)).map (fun z => (Y z.1 + z.2, L z.1))

theorem info_shift [StandardBorelSpace α] [Nonempty α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → Space n} {L : Ω → α}
    (hX : Measurable X) (hY : Measurable Y) (hL : Measurable L) {h : ℝ} (hh : 0 < h)
    (hi : Integrable (fun ω => ‖Y ω - X ω‖ ^ 2) μ) :
    ListIndex.info (added μ Y L h) (μ.map L) ≤
      ListIndex.info (joint μ X L) (μ.map L) +
        ENNReal.ofReal ((∫ ω, ‖Y ω - X ω‖ ^ 2 ∂μ) / (2*h)) := by
  let ν := (joint μ X L).fst
  let u := μ.map L
  let R := (ν.prod (normal n h)).map (fun z => z.1 + z.2)
  let T := fun z : (Space n × α) × Space n => (z.1.1 + z.2, z.1.2)
  have ht : Measurable T := (measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd
  have hsum : Measurable (fun z : Space n × Space n => z.1 + z.2) := by fun_prop
  have hJ : IsProbabilityMeasure (joint μ X L) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hL).aemeasurable).mpr inferInstance
  have hu : IsProbabilityMeasure u :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hν : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hR : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hsum.aemeasurable).mpr inferInstance
  have ha : Measurable (fun z : Ω × Space n => (Y z.1 + z.2, L z.1)) := by fun_prop
  have hadd : IsProbabilityMeasure (added μ Y L h) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  have he : ((ν.prod u).prod (normal n h)).map T = R.prod u := by
    have hperm : MeasurePreserving
        (fun z : (Space n × α) × Space n => ((z.1.1,z.2),z.1.2))
        ((ν.prod u).prod (normal n h)) ((ν.prod (normal n h)).prod u) :=
      (measurePreserving_prodAssoc ν (normal n h) u).symm.comp
        (((MeasurePreserving.id ν).prod Measure.measurePreserving_swap).comp
          (measurePreserving_prodAssoc ν u (normal n h)))
    have hd : MeasurePreserving (fun z : Space n × Space n => z.1 + z.2)
        (ν.prod (normal n h)) R := ⟨hsum,rfl⟩
    exact ((hd.prod (MeasurePreserving.id u)).comp hperm).map_eq
  have hf := (klDiv_map_le _ _ ht).trans (HeatShift.coupled_normal μ (ν.prod u)
    (hX.prodMk hL) (hY.sub hX) hh hi)
  rw [he, Measure.map_map ht (by fun_prop)] at hf
  have hh' : T ∘ (fun z : Ω × Space n => ((X z.1,L z.1),(Y-X) z.1 + z.2)) =
      (fun z => (Y z.1 + z.2,L z.1)) := by
    funext z
    simp [T, ← add_assoc]
  rw [hh'] at hf
  have hj := ListIndex.chain (added μ Y L h) R u
  exact (le_add_self (a := ListIndex.info (added μ Y L h) u)
    (b := klDiv (added μ Y L h).fst R)).trans (hj.symm.le.trans hf)

/-- A coupling of the two readings, possibly averaged over side information.
The added isotropic variance can exceed the guaranteed lower bound h. -/
inductive Continuation : ℝ → ℝ → ℝ → ℝ → Prop where
  | coupled {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α]
      [Nonempty α] {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
      {X Y : Ω → Space n} {L : Ω → α} {h C k : ℝ}
      (hX : Measurable X) (hY : Measurable Y) (hL : Measurable L) (hk : h ≤ k)
      (hi : Integrable (fun ω => ‖Y ω - X ω‖ ^ 2) μ)
      (cost : (∫ ω, ‖Y ω - X ω‖^2 ∂μ) ≤ C)
      (hf : ListIndex.info (joint μ X L) (μ.map L) ≠ ∞) :
      Continuation (2 * (ListIndex.info (joint μ X L) (μ.map L)).toReal)
        (2 * (ListIndex.info (added μ Y L k) (μ.map L)).toReal) h C
  | average {ι : Type} [MeasurableSpace ι] (ν : Measure ι) {U V C : ι → ℝ} {h : ℝ}
      (hU : Integrable U ν) (hV : Integrable V ν) (hC : Integrable C ν)
      (hc : ∀ i, Continuation (U i) (V i) h (C i)) :
      Continuation (∫ i, U i ∂ν) (∫ i, V i ∂ν) h (∫ i, C i ∂ν)

theorem mean {B M h C : ℝ} (hc : Continuation B M h C) (hh : 0 < h) :
    M ≤ B + C/h := by
  induction hc with
  | @coupled Ω α _ _ _ _ n μ _ X Y L h C k hX hY hL hk hi cost hf =>
    have hk' := hh.trans_le hk
    have hu := info_shift μ hX hY hL hk' hi
    have hu' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hf, ENNReal.ofReal_ne_top⟩) hu
    have hnn : 0 ≤ ∫ ω, ‖Y ω-X ω‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg hnn (by positivity))] at hu'
    have hcost : (∫ ω, ‖Y ω-X ω‖^2 ∂μ) / k ≤ C/h :=
      div_le_div₀ (hnn.trans cost) cost hh hk
    rw [show ∀ x : ℝ, x / (2*k) = x / k / 2 from fun x => by ring] at hu'
    linarith only [hu', hcost]
  | average ν hU hV hC _ ih =>
    rw [← integral_div, ← integral_add hU (hC.div_const _)]
    exact integral_mono hV (hU.add (hC.div_const _)) (fun i => ih i hh)

end Six.FineInformation
