import Six.OutputSecondGaussian
import Six.OutputSecondLast
import Six.OutputSecondDraw
import Six.OutputSecondTable

/-! Marginalizing the full observation of the interfering word.
The finite symbol is sampled from its original posterior given the
label, then the clean part is read with independent standard noise. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory
  PilotCharge Comparison Real
open scoped ENNReal ProbabilityTheory

variable {Ω U V ι : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → U} {I : Ω → ι} {m : ℕ} {Z Y : Ω → Space m}

theorem finite_signal [Fintype ι] [MeasurableSingletonClass ι]
    (X : ι → Space m) (hi : Measurable I) : MemLp (X ∘ I) 2 μ :=
  MemLp.of_bound ((measurable_of_finite X).comp hi).aestronglyMeasurable ‖X‖
    (ae_of_all _ fun z => norm_le_pi_norm X (I z))

private theorem known_shrink
    (hl : Measurable L) (hi : Measurable I) (hy : Measurable Y)
    (hk : conditionalKL μ Y (fun z => (L z,I z)) 1 ≠ ∞) :
    conditionalKL μ Y L 1 ≠ ∞ := by
  unfold conditionalKL at hk ⊢
  rw [← flip_given μ (normal m 1) (hl.prodMk hi) hy] at hk
  rw [← flip_given μ (normal m 1) hl hy]
  have h := givenD_shrink μ (normal m 1) (hl.prodMk hi) hy measurable_fst
  exact ne_top_of_le_ne_top hk h

private theorem finite_shift {D : U → Space m}
    (hl : Measurable L) (hd : Measurable D) (hd' : MemLp (D ∘ L) 2 μ)
    (hz : MeasurePreserving Z μ (stdGaussian (Space m))) (hind : IndepFun Z L μ)
    (he : ∀ z, Y z = D (L z) + Z z) :
    conditionalKL μ Y L 1 ≠ ∞ := by
  have hz' : MemLp Z 2 μ := IsGaussian.memLp_two_id.comp_measurePreserving hz
  have h₀ := (gaussian_given hl hz hind).1.trans_ne ENNReal.zero_ne_top
  have hu : Y = (fun z => Z z + D (L z)) :=
    funext fun z => (he z).trans (add_comm _ _)
  rw [hu]
  exact conditionalKL_translate_finite one_pos one_pos hl hz.measurable hd hz' hd' h₀

theorem signal_given [Fintype ι] [MeasurableSingletonClass ι] (X : ι → Space m)
    (hl : Measurable L) (hi : Measurable I)
    (hz : MeasurePreserving Z μ (stdGaussian (Space m)))
    (hind : IndepFun Z (fun z => (L z,I z)) μ)
    (he : ∀ z, Y z = X (I z) + Z z) :
    conditionalKL μ Y L 1 ≠ ∞ := by
  let S := fun z => (L z,I z)
  let D := fun z : U × ι => X z.2
  have hd : Measurable D := (measurable_of_finite X).comp measurable_snd
  have hs : Measurable S := hl.prodMk hi
  have hy : Measurable Y := by
    rw [funext he]
    exact (hd.comp hs).add hz.measurable
  have hd' : MemLp (D ∘ S) 2 μ := finite_signal μ X hi
  exact known_shrink μ hl hi hy (finite_shift μ hs hd hd' hz hind he)

theorem drop_labels {A : Type} [MeasurableSpace A] (R : Kernel V ι) [IsMarkovKernel R]
    (ν : Measure V) (ρ : Measure A) [IsProbabilityMeasure ρ]
    {T : U → V} (ht : Measurable T) {N : Ω → A}
    (ho : MeasurePreserving T (μ.map L) ν)
    (hj : MeasurePreserving (fun z => ((L z,I z),N z)) μ
      (((μ.map L) ⊗ₘ R.comap T ht).prod ρ)) :
    MeasurePreserving (fun z => ((T (L z),I z),N z)) μ ((ν ⊗ₘ R).prod ρ) := by
  let : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hj.measurable.fst.fst.aemeasurable).mpr inferInstance
  have hm := ht.prodMap (measurable_id (α := ι))
  have hf : MeasurePreserving (Prod.map T id) ((μ.map L) ⊗ₘ R.comap T ht) (ν ⊗ₘ R) := by
    refine ⟨hm,?_⟩
    rw [← ho.map_eq]
    ext s hs
    rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm),
      Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) ht]
    rfl
  exact (hf.prod (MeasurePreserving.id ρ)).comp hj

variable [StandardBorelSpace U] [Nonempty U] {b : ℕ} (G : V ≃ᵐ Space b × Space m)
    {O : Ω → V} {t : ℝ} {M : U → Space b} {W : Ω → Space b}

local notation "X" => (Prod.fst ∘ G ∘ O)
local notation "S" => (fun z => (L z,X z))

theorem joint_finite [Fintype ι] [MeasurableSingletonClass ι] (F : ι → Space m)
    (hl : Measurable L) (hi : Measurable I) (ho : Measurable O)
    (hm : Measurable M) (hm' : MemLp (M ∘ L) 2 μ)
    (hw : MeasurePreserving W μ (stdGaussian (Space b))) (hw' : IndepFun W L μ)
    (ht : 0 < t) (hx : ∀ z, X z = √t • W z + M (L z))
    (hz : MeasurePreserving Z μ (stdGaussian (Space m)))
    (hind : IndepFun Z (fun z => (S z,I z)) μ)
    (he : ∀ z, (G (O z)).2 = F (I z) + Z z) :
    mi μ O L ≠ ∞ := by
  have h₀ := (innovation_entropy ht one_pos hl hm hm' hw hw' hx).1
  have hu := (G.measurable.comp ho).fst
  have hv := (G.measurable.comp ho).snd
  have h₁ := signal_given μ F (hl.prodMk hu) hi hz hind he
  let Q := (normal b 1).prod (normal m 1)
  have hh : givenD μ L (G ∘ O) Q ≠ ∞ := by
    have hc := product μ (normal b 1) (normal m 1) hl hu hv
    rw [flip_given μ _ hl hu,flip_given μ _ (hl.prodMk hu) hv] at hc
    exact hc.trans_ne (ENNReal.add_ne_top.mpr ⟨h₀,h₁⟩)
  rw [marginal_cost μ Q hl (G.measurable.comp ho),mi_view μ G hl ho] at hh
  exact (ENNReal.add_ne_top.mp hh).2

end Six.OutputSecond
