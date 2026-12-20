import Six.MeanDegradeInitial

/-! Restore the original order of the pilot for the synchronized
comparison. The two independent pilot noises make both conditional
divergences finite before the finite approximations are taken. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel GaussianInputs
  Real FrameBridge Frames Comparison PhasePrice
open scoped ENNReal

variable {n l r : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (b : Heats)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Space (count d w j)) (L : Ω → Space l) (Y : Ω → Space r)

local notation "a" => count d w j
local notation "G" => normal r b.d
local notation "ν" => μ.prod G
local notation "t" => v.g*(1-k.θ)
local notation "W" => SyncJoin.side Y
local notation "U" => L ∘ (Prod.fst : Ω × Space r → Ω)
local notation "B" => (A ∘ (Prod.fst : Ω × Space r → Ω))
local notation "e" => SyncJoin.axes a
local notation "S" => increment d w j k v b
local notation "J" => initialLaw d w j k v b μ A L Y
local notation "R" => initialRef k v b μ Y l

def afterLaw := heated e J S

theorem after_finite {δ : ℝ} (hv : Valid v δ) (hfresh : k.θ < 1)
    (ha : Measurable A) (hl : Measurable L) (hy : Measurable Y)
    (hA : MemLp A 2 μ) (hL : MemLp L 2 μ) :
    klDiv (afterLaw d w j k v b μ A L Y) ((normal a (newVariance k v b)).prod R) ≠ ∞ := by
  let ρ := (ν).map W
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (SyncJoin.side_meas hy).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (R) :=
    inferInstanceAs (IsProbabilityMeasure ((normal l (KL v.g v.p + k.θ)).prod ρ))
  have ht := mul_pos hv.hg (sub_pos.mpr hfresh)
  have hc : 0 < KL v.g v.p + k.θ :=
    add_pos_of_pos_of_nonneg (add_pos hv.hp (mul_pos hv.hg (add_pos one_pos hv.hp))) k.θ_nonneg
  have hw := SyncJoin.side_meas hy
  have hu : Measurable (U) := hl.comp measurable_fst
  have hz := extend_meas hw hu
  have hb : Measurable ((B) ∘ (Prod.fst : (Ω × Space r) × Space l → Ω × Space r)) :=
    (ha.comp measurable_fst).comp measurable_fst
  have hi := (hA.comp_fst G).comp_fst (normal l t)
  have hk := extend_finite ν ρ hw hu (hL.comp_fst G) ht hc
    (by change klDiv ρ ρ ≠ ∞; rw [klDiv_self]; exact ENNReal.zero_ne_top)
  let : IsProbabilityMeasure (J) := extend_probability _ hz hb _
  have h₀ : klDiv J ((normal a (oldVariance k v)).prod R) ≠ ∞ :=
    extend_finite _ R hz hb hi hv.hg (old_pos k v hv) hk
  have h₁ := heat_drop e J R (fun _ => oldVariance k v) S (fun _ => (old_pos k v hv).le)
    (increment_nonneg d w j k v b hv)
  rw [FineBlock.gaussian_const] at h₁
  rw [← FineBlock.gaussian_const e (newVariance k v b)]
  exact (reference_joint e (heated e J S) R _ (fun _ => newVariance k v b)
    (fun i => add_pos_of_pos_of_nonneg (old_pos k v hv) (increment_nonneg d w j k v b hv i))
    (fun _ => new_pos k v b hv)
    (heated_moment e J S (extend_moment _ hz hb hi v.g).norm.integrable_sq)
    (ne_top_of_le_ne_top h₀ h₁)).1

variable {p : ℕ} (σ : Space p ≃ᵐ Space (count d w j) × Space l)

def reorder (s : ℕ) : (Space p × Space s) ≃ᵐ (Space (count d w j) × Space l × Space s) :=
  (MeasurableEquiv.prodCongr σ (MeasurableEquiv.refl (Space s))).trans MeasurableEquiv.prodAssoc

theorem reorder_ref (ρ : Measure (Space p)) [IsProbabilityMeasure ρ]
    (hσ : MeasurePreserving σ ρ
      ((normal a (newVariance k v b)).prod (normal l (KL v.g v.p + k.θ))))
    (η : Measure (Space r)) [IsProbabilityMeasure η] :
    MeasurePreserving (reorder d w j σ r) (ρ.prod η)
      ((normal a (newVariance k v b)).prod ((normal l (KL v.g v.p + k.θ)).prod η)) :=
  (measurePreserving_prodAssoc _ _ _).comp (hσ.prod (MeasurePreserving.id η))

theorem identify {δ : ℝ} (hv : Valid v δ) (hfresh : k.θ < 1)
    (ha : Measurable A) (hl : Measurable L) (hy : Measurable Y)
    (hA : MemLp A 2 μ) (hL : MemLp L 2 μ)
    (D E N : Ω → Space p) (q g : Fin p → ℝ)
    (hσ : MeasurePreserving σ (HeatBlocks.gaussian (SyncJoin.axes p) (fun i => q i + g i))
      ((normal a (newVariance k v b)).prod (normal l (KL v.g v.p + k.θ))))
    (hlaw : ((ν).map (fun z => (D z.1 + E z.1 + N z.1,W z))).map (reorder d w j σ r) =
      afterLaw d w j k v b μ A L Y) (o : Observation) :
    SyncJoin.initialKL μ D E N Y q g (fun _ => b.d) ≠ ∞ ∧
    (initial d w j k v b μ A L Y o).ψ = SyncJoin.initialPsi μ D E N Y q g (fun _ => b.d) := by
  let : IsProbabilityMeasure ((ν).map W) :=
    (Measure.isProbabilityMeasure_map_iff (SyncJoin.side_meas hy).aemeasurable).mpr inferInstance
  have he : SyncJoin.initialKL μ D E N Y q g (fun _ => b.d) =
      klDiv (afterLaw d w j k v b μ A L Y) ((normal a (newVariance k v b)).prod R) := by
    unfold SyncJoin.initialKL
    rw [FineBlock.gaussian_const]
    dsimp only
    rw [Channel.kl_rearrange _ _ (reorder d w j σ r),hlaw,
      (reorder_ref d w j k v b σ _ hσ ((ν).map W)).map_eq]
    rfl
  refine ⟨he.trans_ne (after_finite d w j k v b μ A L Y hv hfresh ha hl hy hA hL),?_⟩
  rw [SyncJoin.initialPsi,he]
  rfl

end Six.MeanDegrade
