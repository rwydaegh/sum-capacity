import Six.OutputSecondEnergy

/-! On the original observation space one may remove the innovation
from the second block before conditioning. The first block and all
the retained data remain independent of it. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Real WithLp
  FineRotation
open scoped ENNReal RealInnerProductSpace

variable {b h r m : ℕ} {ι : Type} [Fintype ι]
    (J : Space r × Space m ≃ᵐ Space b × Space h)
    (e : OrthonormalBasis ι ℝ (Space m)) (s : ι → ℝ) {θ d : ℝ}
    {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → U}
    {W : Ω → Space b} {Z : Ω → Space h} {O : Ω → Space r × Space m}
    {P : U → Space b × Space h} {F : U → Space m}

local notation "c" => coefficient s θ d
local notation "α" => √(OutputError.v₀ θ d)
local notation "V" => Space r × Space m
local notation "D" => Space b × Space h
local notation "L" => FineRotation.diag e c
local notation "G" => separate J e c α
local notation "R" => leftover J e c α
local notation "γ" => Measure.prod (stdGaussian (Space b)) (stdGaussian (Space h))
local notation "Y" => (fun z => (W z,Z z))
local notation "B" => (fun z => Prod.snd (O z) - F (A z))

theorem pair_source (ha : Measurable A)
    (hw : MeasurePreserving W μ (stdGaussian (Space b)))
    (hz : MeasurePreserving Z μ (stdGaussian (Space h)))
    (hi : IndepFun W (fun z => (A z,Z z)) μ) (hj : IndepFun Z A μ) :
    MeasurePreserving (fun z => (Y z,A z)) μ ((γ).prod (μ.map A)) := by
  let : IsProbabilityMeasure (μ.map A) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  have hc : MeasurePreserving (fun z => (Z z,A z)) μ ((stdGaussian (Space h)).prod (μ.map A)) :=
    ⟨hz.measurable.prodMk ha,by rw [hj.map_prod_eq_prod_map_map hz.measurable.aemeasurable
      ha.aemeasurable,hz.map_eq]⟩
  have hd : IndepFun W (fun z => (Z z,A z)) μ := hi.comp measurable_id measurable_swap
  have ht := (indepFun_iff_hasLaw_prodMk_prod hw.hasLaw hc.hasLaw).mp hd
  exact ((measurePreserving_prodAssoc (stdGaussian (Space b)) (stdGaussian (Space h))
    (μ.map A)).symm MeasurableEquiv.prodAssoc).comp
      (ht.measurePreserving (hw.measurable.prodMk hc.measurable))

set_option maxHeartbeats 320000 in
theorem component (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d)
    (hadd : ∀ p q, J (p+q) = J p + J q)
    (hn : ∀ p, ‖(J p).1‖^2 + ‖(J p).2‖^2 = ‖p.1‖^2 + ‖p.2‖^2)
    (hs : ∀ z, ‖(J (0,z)).1‖^2 = ‖diag e s z‖^2)
    (ha : Measurable A) (hp : Measurable P) (hf : Measurable F)
    (hj : MeasurePreserving (fun z => (Y z,A z)) μ ((γ).prod (μ.map A)))
    (ho : ∀ z, J (O z) = P (A z) + (α • W z,Z z))
    (hz : MeasurePreserving B μ (stdGaussian (Space m))) :
    MeasurePreserving (G ∘ Y) μ (stdGaussian (Space m)) ∧
    IndepFun (G ∘ Y) (fun z => (A z,(O z).1)) μ ∧
    (∫ z, ‖B z - (G) (Y z)‖^2 ∂μ) = ∑ i, 2 * (1-(c) i) := by
  let : IsProbabilityMeasure (μ.map A) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  have hr := leftover_meas J e c α
  let : IsProbabilityMeasure ((γ).map R) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have hk := separate_law J e s ht ht' hd hadd hn hs
  have h := (measurePreserving_prodAssoc (stdGaussian (Space m)) ((γ).map R) (μ.map A)).comp
    ((hk.prod (MeasurePreserving.id _)).comp hj)
  have hg : MeasurePreserving (G ∘ Y) μ (stdGaussian (Space m)) :=
    measurePreserving_fst.comp h
  have hI : IndepFun (G ∘ Y) (fun z => ((R) (Y z),A z)) μ :=
    (indepFun_iff_hasLaw_prodMk_prod hg.hasLaw (measurePreserving_snd.comp h).hasLaw).mpr h.hasLaw
  let U₀ := fun z : WithLp 2 V × U => J.symm (P z.2) + z.1.ofLp
  have hU : Measurable U₀ := (J.symm.measurable.comp (hp.comp measurable_snd)).add
    ((MeasurableEquiv.toLp 2 V).symm.measurable.comp measurable_fst)
  have he (z) : O z = J.symm (P (A z)) + centeredPair J α (Y z) := by
    apply J.injective
    rw [ho,hadd,MeasurableEquiv.apply_symm_apply,centeredPair,MeasurableEquiv.apply_symm_apply]
  have hu (z) : U₀ ((R) (Y z),A z) = O z - (0,L ((G) (Y z))) := by
    unfold U₀ leftover
    rw [he,add_sub_assoc]
  have h₁ : IndepFun (G ∘ Y) (fun z => (A z,(O z).1)) μ := by
    let V₁ := fun z : WithLp 2 V × U => (z.2,(U₀ z).1)
    have hV : Measurable V₁ := measurable_snd.prodMk hU.fst
    have hh := hI.comp measurable_id hV
    have heq : V₁ ∘ (fun z => ((R) (Y z),A z)) = (fun z => (A z,(O z).1)) := by
      funext z
      simp only [Function.comp_apply,V₁,hu,Prod.fst_sub,sub_zero]
    rw [heq] at hh
    exact hh
  have h₂ : IndepFun (G ∘ Y) (fun z => B z - L ((G) (Y z))) μ := by
    let V₂ := fun z : WithLp 2 V × U => (U₀ z).2 - F z.2
    have hV : Measurable V₂ := hU.snd.sub (hf.comp measurable_snd)
    have hh := hI.comp measurable_id hV
    have heq : V₂ ∘ (fun z => ((R) (Y z),A z)) = (fun z => B z - L ((G) (Y z))) := by
      funext z
      simp only [Function.comp_apply,V₂,hu,Prod.snd_sub]
      abel
    rw [heq] at hh
    exact hh
  exact ⟨hg,h₁,residual_energy e c hg hz h₂⟩

end Six.OutputSecond
