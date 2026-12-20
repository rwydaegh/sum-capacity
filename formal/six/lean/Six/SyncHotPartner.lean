import Six.SyncJoinProfile
import Six.SyncJoinMarginal
import Six.NoisyConditional

/-! Couple the high block at heat 1.6 to a Gaussian of variance 2.6,
retaining the original message and Gaussian increment. -/

noncomputable section
namespace Six.SyncHot
open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  Letters.Entropy HeatBlocks Real SyncJoin GaussianInputs
open scoped ENNReal ProbabilityTheory

variable {m : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem plain_partner (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → Space m} (hy : Measurable Y)
    {q D : ℝ} (hq : 0 < q) (hd : 0 ≤ D)
    (hk : klDiv (μ.map Y) (normal m q) ≤ ENNReal.ofReal (D/2)) :
    ∃ ρ : Measure (Ω × Space m), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ μ ∧ MeasurePreserving Prod.snd ρ (normal m q) ∧
      Integrable (fun z => ‖Y z.1-z.2‖^2) ρ ∧ (∫ z, ‖Y z.1-z.2‖^2 ∂ρ) ≤ q*D := by
  have hm : Measurable (Prod.mk () : Space m → Unit × Space m) := measurable_prodMk_left
  have hc := (klDiv_map_le _ _ hm).trans hk
  rw [Measure.map_map hm hy, ← Measure.dirac_prod] at hc
  have he : μ.map (fun _ => ()) = Measure.dirac () := by
    rw [Measure.map_const,measure_univ,one_smul]
  rw [← he] at hc
  obtain ⟨K,hK,hp,hi,hu⟩ := NoisyConditional.partner μ (L := fun _ => ()) measurable_const
    hy hq (div_nonneg hd zero_le_two) hc
  have hs := congrArg Measure.snd hp
  rw [Measure.snd_map_prodMk measurable_const measurable_snd,Measure.snd_prod] at hs
  exact ⟨μ ⊗ₘ K,inferInstance,⟨measurable_fst,Measure.fst_compProd _ _⟩,⟨measurable_snd,hs⟩,
    hi,hu.trans_eq (by ring)⟩

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Law ι) (Y : ι → Space m)

theorem high_kl :
    klDiv ((p.dist.prod (normal m 1.6)).map (side Y)) (normal m 2.6) =
      ENNReal.ofReal (marginal p.dist Y 1 1.6/2) := by
  have hl : (p.dist.prod (GaussianInputs.normal m 1.6)).map (side Y) =
      HeatBlocks.law (axes m) p Y (fun _ => 1.6) := by
    have hu : MeasurePreserving (fun z : Space m => √1.6 • z)
        (stdGaussian (Space m)) (GaussianInputs.normal m 1.6) :=
      ⟨measurable_id.const_smul (√1.6), rfl⟩
    have hs := (MeasurePreserving.id p.dist).prod hu
    rw [← hs.map_eq, Measure.map_map (side_meas (measurable_of_finite Y)) hs.measurable,
      HeatBlocks.law]
    congr 1
    funext z
    simp only [Function.comp_apply, side, rootMap, FineRotation.diag_const]
    rfl
  rw [marginal_D p Y (by norm_num), hl, show (2.6:ℝ) = 1+1.6 by norm_num,
    ← FineBlock.gaussian_const (axes m) (1+1.6)]
  exact D_kl _ _ _ (fun _ => 1) _ (fun _ => by norm_num) (fun _ => by norm_num)

abbrev Joined (ι : Type) (m : ℕ) := (ι × Space m) × Space m

theorem partner :
    ∃ ρ : Measure (Joined ι m), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ (p.dist.prod (normal m 1.6)) ∧
      MeasurePreserving Prod.snd ρ (normal m 2.6) ∧
      Integrable (fun z => ‖Y z.1.1 + z.1.2 - z.2‖^2) ρ ∧
      (∫ z, ‖Y z.1.1 + z.1.2 - z.2‖^2 ∂ρ) ≤ 2.6*marginal p.dist Y 1 1.6 :=
  plain_partner (p.dist.prod (normal m 1.6)) (D := marginal p.dist Y 1 1.6) (q := 2.6) (side_meas (measurable_of_finite Y)) (by norm_num)
    (by unfold marginal; positivity) (high_kl p Y).le

end Six.SyncHot
