import Six.OutputSecondDisclose

/-! After the second label disclosure, expose the shared output first.
The entropy of the remaining block then conditions on that output
as well as on both senders' disclosed data. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

variable {Ω U V W : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → U}

theorem givenD_reindex {X : Ω → V} (Q : Measure V) [IsProbabilityMeasure Q]
    (F : V ≃ᵐ W) (hs : Measurable S) (hx : Measurable X) :
    givenD μ S X Q = givenD μ S (F ∘ X) (Q.map F) := by
  let : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map (fun z => (S z,X z))) :=
    (Measure.isProbabilityMeasure_map_iff (hs.prodMk hx).aemeasurable).mpr inferInstance
  let e := (MeasurableEquiv.refl U).prodCongr F
  have he := kl_rearrange (μ.map (fun z => (S z,X z))) ((μ.map S).prod Q) e
  have hp := Measure.map_prod_map (μ.map S) Q measurable_id F.measurable
  rw [Measure.map_id] at hp
  rw [Measure.map_map e.measurable (hs.prodMk hx)] at he
  erw [← hp] at he
  exact he

variable {r b m : ℕ} (F : Space r ≃ᵐ Space b × Space m) {D : Ω → Space r} {g : ℝ}

local notation "B" => (Prod.fst ∘ F ∘ D)
local notation "E" => (Prod.snd ∘ F ∘ D)
local notation "T" => (fun ω => (S ω,E ω))

omit [IsProbabilityMeasure μ] in
private theorem split_energy (hd : Measurable D) (hi : MemLp D 2 μ)
    (hn : ∀ z, ‖(F z).1‖^2 + ‖(F z).2‖^2 = ‖z‖^2) :
    MemLp B 2 μ ∧ MemLp E 2 μ ∧
      (∫ ω, ‖D ω‖^2 ∂μ) = (∫ ω, ‖B ω‖^2 ∂μ) + (∫ ω, ‖E ω‖^2 ∂μ) := by
  have h := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hi
  have hb := (F.measurable.comp hd).fst
  have he := (F.measurable.comp hd).snd
  have hi₁ : Integrable (fun ω => ‖B ω‖^2) μ := h.mono' (hb.norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _),← hn]
      exact le_add_of_nonneg_right (sq_nonneg _))
  have hi₂ : Integrable (fun ω => ‖E ω‖^2) μ := h.mono' (he.norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _),← hn]
      exact le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨(memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mpr hi₁,
    (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mpr hi₂,?_⟩
  rw [← integral_add hi₁ hi₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hn (D ω)).symm)

theorem sideH_split (hs : Measurable S) (hd : Measurable D) (hi : MemLp D 2 μ)
    (hr : r = b + m) (hn : ∀ z, ‖(F z).1‖^2 + ‖(F z).2‖^2 = ‖z‖^2)
    (hf : (normal r g).map F = (normal b g).prod (normal m g))
    (hk : givenD μ S D (normal r g) ≠ ∞) :
    MemLp B 2 μ ∧ MemLp E 2 μ ∧ givenD μ S E (normal m g) ≠ ∞ ∧
      conditionalKL μ B T g ≠ ∞ ∧
      sideH μ S D g = sideH μ S E g + conditionalH μ B T g := by
  obtain ⟨hb',he',hpow⟩ := split_energy μ F hd hi hn
  have hb : Measurable B := (F.measurable.comp hd).fst
  have he : Measurable E := (F.measurable.comp hd).snd
  have hj : givenD μ S D (normal r g) =
      givenD μ S E (normal m g) + conditionalKL μ B T g := by
    rw [givenD_reindex μ (normal r g) F hs hd,hf]
    refine (product μ (normal b g) (normal m g) hs hb he).trans ?_
    rw [exchange μ _ _ hs hb he,flip_given μ (normal b g) (hs.prodMk he) hb]
    rfl
  obtain ⟨he₀,hb₀⟩ := ENNReal.add_ne_top.mp (hj.symm.trans_ne hk)
  refine ⟨hb',he',he₀,hb₀,?_⟩
  have hr' : (r:ℝ) = b + (m:ℝ) := by exact_mod_cast hr
  rw [sideH,sideH,conditionalH,hj,ENNReal.toReal_add he₀ hb₀,hpow,hr']
  ring

theorem sideH_shift {X : Ω → Space b} {Δ : U × Space m → Space b} {a : ℝ}
    (hg : 0 < g) (ha : a^2 = g) (hs : Measurable S) (hd : Measurable D)
    (hi : MemLp D 2 μ) (hr : r = b + m)
    (hn : ∀ z, ‖(F z).1‖^2 + ‖(F z).2‖^2 = ‖z‖^2)
    (hf : (normal r g).map F = (normal b g).prod (normal m g))
    (hk : givenD μ S D (normal r g) ≠ ∞)
    (hx : Measurable X) (hΔ : Measurable Δ) (hΔ' : MemLp (Δ ∘ T) 2 μ)
    (hid : ∀ ω, B ω + Δ (T ω) = a • X ω) :
    givenD μ S E (normal m g) ≠ ∞ ∧ conditionalKL μ X T 1 ≠ ∞ ∧
      sideH μ S D g = sideH μ S E g + (b * log g + conditionalH μ X T 1) := by
  obtain ⟨hb',_,he₀,hb₀,h⟩ := sideH_split μ F hs hd hi hr hn hf hk
  have hb : Measurable B := (F.measurable.comp hd).fst
  have ht : Measurable T := hs.prodMk (F.measurable.comp hd).snd
  have ha₀ : a ≠ 0 := by intro h₀; rw [h₀,zero_pow (by decide : 2 ≠ 0)] at ha; exact hg.ne ha
  have hk' := conditionalKL_translate_finite hg hg ht hb hΔ hb' hΔ' hb₀
  have hh := conditionalH_translate hg hg ht hb hΔ hb' hΔ' hb₀
  have hk'' := conditionalKL_scale (μ := μ) ha₀ one_pos ht hx
  have hh' := conditionalH_scale (μ := μ) ha₀ one_pos ht hx
  rw [mul_one,ha] at hk'' hh'
  rw [funext hid,hk''] at hk'
  rw [funext hid,hh'] at hh
  exact ⟨he₀,hk',h.trans (congrArg (sideH μ S E g + ·) hh.symm)⟩

end Six.OutputSecond
