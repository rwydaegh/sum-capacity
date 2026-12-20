import Six.FineBlockHeated

/-! # Reverse comparison of a noisy class mean and the actual block

Couple the actual residual to its diagonal partner at the later mean
heat. The diagonal partner has at least that much variance in every
coordinate. Degradation can therefore only reduce its information.
This choice avoids an anisotropic continuation of the actual block.
-/

noncomputable section
namespace Six.OutputError

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Channel.GaussianInputs FineBlock FineInformation Real
open scoped ENNReal ProbabilityTheory

variable {α β κ ι : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [Fintype κ] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n)) {m : α → Space n}
    {b w h D : ℝ}

/-- The information of a bounded mean given any law of the tags. -/
theorem mean_cap (ρ : Measure α) [IsProbabilityMeasure ρ]
    (hm : Measurable m) (hw : 0 < w) {M : ℝ} (hM : ∀ a, ‖m a‖^2 ≤ M) :
    ListIndex.info (block e ρ m id (fun _ => w)) ρ ≤ ENNReal.ofReal (M/(2*w)) := by
  let O : α → Space n := fun _ => 0
  have hO : Measurable O := measurable_const
  have hj : joint ρ O id = (ρ.map O).prod ρ := by
    have hc := (indepFun_const_left (μ := ρ) (0 : Space n) (id : α → α)).map_prod_eq_prod_map_map
      hO.aemeasurable measurable_id.aemeasurable
    rw [Measure.map_id] at hc
    exact hc
  have hz : ListIndex.info (joint ρ O id) ρ = 0 := by
    have hf : (joint ρ O id).fst = ρ.map O := Measure.fst_map_prodMk hO measurable_id
    rw [ListIndex.info,hf,hj,klDiv_self]
  have hb (a) : ‖m a - O a‖^2 ≤ M := by simpa [O] using hM a
  have hi : Integrable (fun a => ‖m a - O a‖^2) ρ :=
    (integrable_const M).mono' ((hm.sub hO).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hb a)
  have hc := info_shift ρ hO hm measurable_id hw hi
  rw [Measure.map_id,hz,zero_add] at hc
  rw [block_const]
  refine hc.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
  exact (integral_mono hi (integrable_const _) hb).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])

theorem backward (T : κ → ℝ) (μ : Measure (α × Space n)) [IsProbabilityMeasure μ]
    (hm : Measurable m) (hw : 0 < w) (hlow : ∀ i, w ≤ T i)
    (hub : ∀ i, T i ≤ b) (hb : 0 ≤ b)
    (hd : divergence e T μ ≤ ENNReal.ofReal D) (hd' : 0 ≤ D)
    (hf : ListIndex.info (block e μ.fst m id (fun _ => w)) μ.fst ≠ ∞)
    (hh : 0 < h) :
    2 * (ListIndex.info (extend (restore μ m) h) μ.fst).toReal ≤
      meanRead e (fun _ => w) μ m + b*D/h := by
  obtain ⟨K,hK,hl,hi,hcost⟩ := partner e T μ (fun i => hw.trans_le (hlow i)) hub hb hd hd'
  let ν := μ ⊗ₘ K
  let L := fun z : (α × Space n) × Space n => z.1.1
  let X := fun z : (α × Space n) × Space n => m z.1.1 + z.2
  let Y := fun z : (α × Space n) × Space n => m z.1.1 + z.1.2
  have hp : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hL : Measurable L := measurable_fst.fst
  have hX : Measurable X := (hm.comp hL).add measurable_snd
  have hY : Measurable Y := (hm.comp hL).add measurable_fst.snd
  have hν : ν.map Prod.fst = μ := by
    rw [← Measure.fst, show ν = μ ⊗ₘ K from rfl, Measure.fst_compProd]
  have h₀ : ν.map L = μ.fst := by
    change ν.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hν, Measure.fst]
  have hr : Measurable (fun z : α × Space n => (m z.1 + z.2,z.1)) :=
    ((hm.comp measurable_fst).add measurable_snd).prodMk measurable_fst
  have h₁ : joint ν X L = block e μ.fst m id T := by
    erw [block, ← hl, Measure.map_map hr (measurable_fst.fst.prodMk measurable_snd)]
    rfl
  have h₂ : joint ν Y L = restore μ m := by
    rw [restore, ← hν, Measure.map_map hr measurable_fst]
    rfl
  have he : (fun z => ‖Y z - X z‖^2) = fun z => ‖z.1.2-z.2‖^2 := by
    funext z
    simp only [X, Y, add_sub_add_left_eq_sub]
  have hi' : Integrable (fun z => ‖Y z-X z‖^2) ν := by rw [he]; exact hi
  have hc : (∫ z, ‖Y z-X z‖^2 ∂ν) ≤ b*D := by rw [he]; exact hcost
  have hmono := block_info_anti e μ.fst hm measurable_id μ.fst (fun _ => w) T
    (fun _ => hw.le) hlow
  have hf' : ListIndex.info (joint ν X L) (ν.map L) ≠ ∞ := by
    rw [h₀,h₁]
    exact ne_top_of_le_ne_top hf hmono
  have hcont := mean (Continuation.coupled ν hX hY hL (le_refl h) hi' hc hf') hh
  rw [← extend_joint ν hY hL,h₀,h₁,h₂] at hcont
  exact hcont.trans (add_le_add (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf hmono)
    (by norm_num)) le_rfl)

end Six.OutputError
