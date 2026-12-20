import Six.FineBlockForward

/-! The forward information comparison with an arbitrary standard
Borel label and an optional side observation. The residual law can
already include observation noise. -/
noncomputable section

namespace Six.FineBlock

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs Letters.Entropy Letters.ShiftLaw Real Finset Six.Label
  FineInformation
open scoped ENNReal ProbabilityTheory

variable {α κ : Type} [MeasurableSpace α] [Fintype κ] {n : ℕ}
    (e : OrthonormalBasis κ ℝ (Space n)) (T : κ → ℝ)
    (μ : Measure (α × Space n)) [IsProbabilityMeasure μ]
    {b D h w : ℝ}

def observed (m : α → Space n) :=
  2 * (ListIndex.info (restore μ m) μ.fst).toReal

def meanRead (m : α → Space n) :=
  2 * (ListIndex.info (block e μ.fst m id T) μ.fst).toReal

variable [StandardBorelSpace α] [Nonempty α]

theorem forward {m : α → Space n} (hm : Measurable m)
    (ht : ∀ i, 0 < T i) (hub : ∀ i, T i ≤ b) (hb : 0 ≤ b)
    (hd : divergence e T μ ≤ ENNReal.ofReal D) (hd' : 0 ≤ D)
    (hf : ListIndex.info (restore μ m) μ.fst ≠ ∞)
    (hh : 0 < h) (hw : ∀ i, T i + h ≤ w) :
    meanRead e (fun _ => w) μ m ≤ meanRead e (fun i => T i+h) μ m ∧
    Continuation (observed μ m) (meanRead e (fun i => T i+h) μ m) h (b*D) := by
  obtain ⟨K,hK,hl,hi,hcost⟩ := partner e T μ ht hub hb hd hd'
  let ν := μ ⊗ₘ K
  let L := fun z : (α × Space n) × Space n => z.1.1
  let X := fun z : (α × Space n) × Space n => m z.1.1 + z.1.2
  let Y := fun z : (α × Space n) × Space n => m z.1.1 + z.2
  have hp : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hL : Measurable L := measurable_fst.fst
  have hX : Measurable X := (hm.comp hL).add measurable_fst.snd
  have hY : Measurable Y := (hm.comp hL).add measurable_snd
  have hν : ν.map Prod.fst = μ := by rw [← Measure.fst, show ν = μ ⊗ₘ K from rfl, Measure.fst_compProd]
  have h₀ : ν.map L = μ.fst := by
    change ν.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hν, Measure.fst]
  have hr : Measurable (fun z : α × Space n => (m z.1 + z.2,z.1)) :=
    ((hm.comp measurable_fst).add measurable_snd).prodMk measurable_fst
  have h₁ : joint ν X L = restore μ m := by
    rw [restore, ← hν, Measure.map_map hr measurable_fst]
    rfl
  have h₂ : joint ν Y L = block e μ.fst m id T := by
    erw [block, ← hl, Measure.map_map hr (measurable_fst.fst.prodMk measurable_snd)]
    rfl
  have h₃ : added ν Y L h = block e μ.fst m id (fun i => T i+h) := by
    rw [← extend_joint ν hY hL, h₂]
    change blur _ (normal n h) = _
    rw [← gaussian_const e h, blur_block e μ.fst hm measurable_id T _ (fun i => (ht i).le)
      (fun _ => hh.le)]
  have he : (fun z => ‖Y z - X z‖^2) = fun z => ‖z.1.2-z.2‖^2 := by
    funext z
    rw [norm_sub_rev]
    simp only [X, Y, add_sub_add_left_eq_sub]
  have hi' : Integrable (fun z => ‖Y z-X z‖^2) ν := by rw [he]; exact hi
  have hc : (∫ z, ‖Y z-X z‖^2 ∂ν) ≤ b*D := by rw [he]; exact hcost
  have hf' : ListIndex.info (joint ν X L) (ν.map L) ≠ ∞ := by rw [h₀, h₁]; exact hf
  have hcont := Continuation.coupled ν hX hY hL (le_refl h) hi' hc hf'
  rw [h₀, h₁, h₃] at hcont
  refine ⟨?_, hcont⟩
  have hu := info_shift ν hX hY hL hh hi'
  have hv := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf', ENNReal.ofReal_ne_top⟩) hu
  rw [h₀, h₃] at hv
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hv
    (block_info_anti e μ.fst hm measurable_id μ.fst _ _ (fun i => (add_pos (ht i) hh).le) hw))
    (by norm_num)

end Six.FineBlock
