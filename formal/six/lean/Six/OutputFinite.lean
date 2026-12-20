import Six.OutputFiniteKeep
import Six.OutputFiniteShift
import Six.OutputSecondDirect

/-! Finiteness of the direct conditional divergence in the retained
experiment, for either sign of the physical gain. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  HighExtras Innovation OutputFinite
open scoped ENNReal

variable {n : ℕ} {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]

local notation "E" => Space n

private theorem finite_reading {A : Type} [MeasurableSpace A] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → A} {Z : Ω → E} {D : A → E} {V : A → U}
    {g p : ℝ} (hg : 0 < g) (hp : 0 < p) (hs : Measurable S) (hz : Measurable Z)
    (hd : Measurable D) (hv : Measurable V) (hz' : MemLp Z 2 μ) (hd' : MemLp (D ∘ S) 2 μ)
    (hk : loss μ (normal n g) S Z ≠ ∞) :
    conditionalKL μ (fun z => D (S z) + Z z) (V ∘ S) p ≠ ∞ := by
  let J := μ.map (fun z => (S z,Z z))
  let : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hs.prodMk hz).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hi : Integrable (fun z => ‖z.2‖^2) J := by
    unfold J
    rw [integrable_map_measure (by fun_prop) (hs.prodMk hz).aemeasurable]
    exact hz'.norm.integrable_sq
  have hj : Integrable (fun z => ‖D z.1 + z.2‖^2) J := by
    unfold J
    rw [integrable_map_measure (by fun_prop) (hs.prodMk hz).aemeasurable]
    exact (hd'.add hz').norm.integrable_sq
  have h := shift_finite (μ.map S) J hg hp hd hi hj hk
  let F := fun z : A × E => (z.2,V z.1)
  have hf : Measurable F := measurable_snd.prodMk (hv.comp measurable_fst)
  let f := fun z : A × E => (z.1,D z.1 + z.2)
  have hm : Measurable f := by unfold f; fun_prop
  let : IsProbabilityMeasure (J.map f) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he := ne_top_of_le_ne_top h (klDiv_map_le _ _ hf)
  have ht : MeasurePreserving V (μ.map S) (μ.map (V ∘ S)) :=
    ⟨hv,Measure.map_map hv hs⟩
  have hl : MeasurePreserving F ((μ.map S).prod (normal n p))
      ((normal n p).prod (μ.map (V ∘ S))) :=
    Measure.measurePreserving_swap.comp (ht.prod (MeasurePreserving.id _))
  rw [hl.map_eq,Measure.map_map hf hm] at he
  unfold J at he
  rw [Measure.map_map (hf.comp hm) (hs.prodMk hz)] at he
  exact he

variable {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ (Space n)) (c s : κ → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {H : Ω → Space n}
    {X R : Raw (Space n) × Ω → Space n} {V : Raw (Space n) × Ω → U} {θ d a p : ℝ}

local notation "M" => Measure.prod (Innovation.law E) μ
local notation "W" => (fun z : Raw E × Ω => (keep e c s θ d (Prod.fst z) (H (Prod.snd z)),Prod.snd z))

/-- The predictor and the retained observations may use both noisy
readings of the original noise and all the auxiliary sample data. -/
theorem retained_finite (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) (ha : a ≠ 0)
    (hp : 0 < p) (hm : Measurable H) (hx : Measurable X) (hr : Measurable R)
    (hv : Measurable V) (hx' : MemLp (X ∘ W) 2 M) (hr' : MemLp (R ∘ W) 2 M) :
    conditionalKL M (receivedA (X ∘ W) (R ∘ W) (fun z => z.1.1) a) (V ∘ W) p ≠ ∞ := by
  let D := fun z => X z + a • R z
  have hw : Measurable W := by unfold keep; fun_prop
  have hz : MeasurePreserving (fun z : Raw E × Ω => z.1.1) M (stdGaussian E) :=
    (show MeasurePreserving Prod.fst (Innovation.law E) (stdGaussian E)
      from measurePreserving_fst).comp measurePreserving_fst
  have hD : Measurable D := hx.add (hr.const_smul a)
  have hD' : MemLp (D ∘ W) 2 M := hx'.add (hr'.const_smul a)
  have hz' : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hk := keep_finite μ e c s a ht ht' hd hm
  have hf := finite_reading (sq_pos_of_ne_zero ha) hp hw (hz.measurable.const_smul a)
    hD hv ((hz'.comp_measurePreserving hz).const_smul a) hD' hk
  have he : receivedA (X ∘ W) (R ∘ W) (fun z => z.1.1) a =
      fun z => D (W z) + a • z.1.1 := by
    funext z
    simp only [receivedA,Function.comp_apply,D,smul_add,add_assoc]
  rw [he]
  exact hf

end Six.OutputSecond
