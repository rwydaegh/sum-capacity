import Six.SyncHotReference
import Six.SyncHotLaw

/-! Continuation by a common additive noise, a unit of heat for the
coupling, and a final independent diagonal increment. -/

noncomputable section
namespace Six.SyncHot
open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Entropy HeatBlocks Real SyncJoin GaussianInputs FrameLabel
open scoped ENNReal

variable {n : ℕ} (S : Finset (Fin n)) {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → Space n}
    {P Q : Measure (Space n)} {b : ℝ}

theorem shared (hx : MeasurePreserving X μ P) (hy : MeasurePreserving Y μ Q)
    (R : Measure (Space n)) [IsProbabilityMeasure R] (hb : 0 ≤ b)
    (hi : Integrable (fun z => ‖Y z - X z‖^2) μ) :
    loss (axes n) S ((Q ∗ R) ∗ normal n 1) (b+1) ≤
      loss (axes n) S (P ∗ R) b + ENNReal.ofReal ((∫ z, ‖Y z - X z‖^2 ∂μ)/2) := by
  have ha := plus_law hx (MeasurePreserving.id R)
  have hc := plus_law hy (MeasurePreserving.id R)
  have hm : Integrable (fun z => ‖Y z.1 + z.2 - (X z.1 + z.2)‖^2) (μ.prod R) := by
    simp only [add_sub_add_right_eq_sub]
    exact hi.comp_fst R
  have he := shifted (axes n) S ha.measurable hc.measurable hb hm
  rw [ha.map_eq,hc.map_eq] at he
  simp only [add_sub_add_right_eq_sub] at he
  rw [integral_fun_fst (fun z => ‖Y z - X z‖^2),probReal_univ,one_smul] at he
  exact he

variable (T V : Fin n → ℝ) {k H : ℝ}

theorem finish (Q : Measure (Space n)) [IsProbabilityMeasure Q]
    (hb : 0 ≤ b+k) (hk : k+1 ≤ H) (ht : ∀ i, 0 ≤ T i)
    (hH : ∀ i, T i+1 ≤ H) (hs : ∀ i ∈ S, T i = k) :
    loss (axes n) S (Q ∗ normal n H) (b+H) ≤
      loss (axes n) S ((Q ∗ gaussian (axes n) T) ∗ normal n 1) (b+k+1) := by
  let U := fun i => T i+1
  let A := fun i => H-U i
  have ha : ∀ i, 0 ≤ A i := fun i => sub_nonneg.mpr (hH i)
  have hu : ∀ i, 0 ≤ U i := fun i => add_nonneg (ht i) zero_le_one
  have hl : ∀ i ∈ S, A i = H-(k+1) := fun i hi => by rw [show A i = H-(T i+1) from rfl,hs i hi]
  have he := padding (axes n) S (Q ∗ gaussian (axes n) U) A (add_nonneg hb zero_le_one)
    (sub_nonneg.mpr hk) hl
  rw [merge Q hu ha (C := fun _ => H) (fun i => by unfold A; ring),
    FineBlock.gaussian_const, show b+k+1+(H-(k+1)) = b+H by ring] at he
  rw [← FineBlock.gaussian_const (axes n) 1,
    merge Q ht (fun _ => zero_le_one) (C := U) (fun _ => rfl)]
  exact he

theorem continued [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hx : MeasurePreserving X μ (P ∗ gaussian (axes n) (fun i => 1.6*V i)))
    (hy : MeasurePreserving Y μ (Q ∗ gaussian (axes n) (fun i => 2.6*V i)))
    (hi : Integrable (fun z => ‖Y z - X z‖^2) μ)
    (hb : 0 ≤ b+k) (hk : k+1 ≤ H) (hv : ∀ i, 0 ≤ V i)
    (ht : ∀ i, 1.6*V i ≤ T i) (hH : ∀ i, T i+V i+1 ≤ H)
    (hs : ∀ i ∈ S, T i = k) (hz : ∀ i ∈ S, V i = 0) :
    loss (axes n) S (Q ∗ normal n H) (b+H) ≤
      loss (axes n) S (P ∗ gaussian (axes n) T) (b+k) +
        ENNReal.ofReal ((∫ z, ‖Y z - X z‖^2 ∂μ)/2) := by
  let R := fun i => T i-1.6*V i
  have hr : ∀ i, 0 ≤ R i := fun i => sub_nonneg.mpr (ht i)
  have h₁ (i) : 0 ≤ 1.6 * V i := mul_nonneg (by norm_num) (hv i)
  have h₂ (i) : 0 ≤ 2.6 * V i := mul_nonneg (by norm_num) (hv i)
  let A := fun i => T i + V i
  have ha (i) : 0 ≤ A i := add_nonneg ((h₁ i).trans (ht i)) (hv i)
  have hl : ∀ i ∈ S, A i = k := fun i h => by unfold A; rw [hs i h,hz i h,add_zero]
  have he := shared S hx hy (gaussian (axes n) R) hb hi
  rw [merge P h₁ hr (C := T) (fun i => by unfold R; ring),
    merge Q h₂ hr (C := A) (fun i => by unfold R A; ring)] at he
  exact (finish S A Q hb hk ha hH hl).trans he

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (p : Law ι) (D : ι → Space n) (q : Law κ) (W : κ → Space n)

theorem measured
    (hx : MeasurePreserving X μ ((p.dist.map D) ∗ gaussian (axes n) (fun i => 1.6*V i)))
    (hy : MeasurePreserving Y μ ((q.dist.map W) ∗ gaussian (axes n) (fun i => 2.6*V i)))
    (hi : Integrable (fun z => ‖Y z - X z‖^2) μ)
    (hb : 0 < b) (hk : 0 < k) (hh : k+1 ≤ H) (hv : ∀ i, 0 ≤ V i)
    (hT : ∀ i, 0 < T i) (ht : ∀ i, 1.6*V i ≤ T i) (hH : ∀ i, T i + V i + 1 ≤ H)
    (hs : ∀ i ∈ S, T i = k) (hz : ∀ i ∈ S, V i = 0) :
    hot q.dist (project (axes n) S ∘ W) (project (axes n) Sᶜ ∘ W) b H ≤
      2 * (CostLow.divergence (LowConditional.joint (axes n) p D S T) (b+k)).toReal +
      ∫ z, ‖Y z-X z‖^2 ∂μ := by
  let : IsProbabilityMeasure (p.dist.map D) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite D).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (q.dist.map W) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite W).aemeasurable).mpr inferInstance
  have he := continued S T V hx hy hi (add_pos hb hk).le hh hv ht hH hs hz
  rw [← FineBlock.gaussian_const (axes n) H,← law_conv q W,← law_conv p D] at he
  have hf : loss (axes n) S (HeatBlocks.law (axes n) p D T) (b+k) ≠ ∞ :=
    (LowConditional.divergence_eq (axes n) p D (fun _ => b) S T hT
      (fun i => add_pos hb (hT i)) (b := b+k) (fun i h => by rw [hs i h])).trans_ne
        ENNReal.ofReal_ne_top
  have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,ENNReal.ofReal_ne_top⟩) he
  have hn : 0 ≤ ∫ z, ‖Y z - X z‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (div_nonneg hn zero_le_two)] at hm
  rw [hot_swap]
  exact (mul_le_mul_of_nonneg_left hm zero_le_two).trans_eq (by
    unfold loss LowConditional.joint
    ring)

end Six.SyncHot
