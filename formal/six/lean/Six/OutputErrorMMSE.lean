import Six.OutputErrorDegrade
import Six.OutputErrorSupport
import Six.OutputErrorSubdivide


/-! # The amplitude pairing bounds prediction risk

For a Gaussian translation, the negative score is the regression of
the noise on the observed vector. The squared residual of this
regression is also the risk of predicting the scaled signal.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real EntranceReal
open scoped ENNReal RealInnerProductSpace

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → E}

local notation "γ" => stdGaussian E

/-- The conditional expectation characterization of Gaussian mixture scores. -/
structure Regression (μ : Measure Ω) (T : Ω → E) : Prop where
  measurable : Measurable (Mixture.score (μ.map T))
  lp : MemLp (fun z : Ω × E => Mixture.score (μ.map T) (T z.1+z.2)) 2 (μ.prod γ)
  project : ∀ F : E → E, Measurable F →
    MemLp (fun z : Ω × E => F (T z.1+z.2)) 2 (μ.prod γ) →
    (∫ z, ⟪Mixture.score (μ.map T) (T z.1+z.2),F (T z.1+z.2)⟫ ∂μ.prod γ) =
      ∫ z, ⟪z.2,F (T z.1+z.2)⟫ ∂μ.prod γ

private theorem noise_orthogonal (hi : MemLp X 2 μ) :
    (∫ w, ⟪w.2,X w.1⟫ ∂μ.prod γ) = 0 := by
  have he : (∫ w, ⟪X w.1,w.2⟫ ∂μ.prod γ) = ⟪∫ w, X w ∂μ, ∫ z, z ∂γ⟫ :=
    integral_prod_bilin (innerSL ℝ) (hi.integrable (by norm_num)) IsGaussian.integrable_id
  rw [integral_id_stdGaussian,inner_zero_right] at he
  exact (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)).trans he

theorem risk_pair (hi : MemLp X 2 μ)
    {s R : ℝ} (hs : 0 < s) (hR : RiskFloor μ X s R)
    (hrg : Regression μ (fun x => s • X x)) :
    s*R ≤ ∫ w, ⟪Mixture.score (μ.map (fun x => s • X x)) (signal X s w),X w.1⟫ ∂μ.prod γ := by
  let T (ω) := s • X ω
  let S := Mixture.score (μ.map T)
  let Y := signal X s
  let g (y : E) := y - S y
  let f (y : E) := s⁻¹ • g y
  have hg : Measurable g := measurable_id.sub hrg.measurable
  have hf : Measurable f := hg.const_smul _
  have hx : MemLp (fun z : Ω × E => X z.1) 2 (μ.prod γ) := hi.comp_fst γ
  have hz : MemLp (fun z : Ω × E => z.2) 2 (μ.prod γ) := IsGaussian.memLp_two_id.comp_snd μ
  have hy : MemLp Y 2 (μ.prod γ) := (hx.const_smul s).add hz
  have hu : MemLp (fun z => S (Y z)) 2 (μ.prod γ) := hrg.lp
  have hv : MemLp (fun z => g (Y z)) 2 (μ.prod γ) := hy.sub hu
  have hir : Integrable (riskAt X s f) (μ.prod γ) :=
    ((hv.const_smul s⁻¹).sub hx).norm.integrable_sq
  have hr := hR f hf hir
  have hm : (∫ z, ⟪S (Y z),g (Y z)⟫ ∂μ.prod γ) =
      ∫ z, ⟪z.2,g (Y z)⟫ ∂μ.prod γ := hrg.project g hg hv
  have he (z : Ω × E) :
      s^2*riskAt X s f z = ⟪z.2,g (Y z)⟫ - ⟪S (Y z),g (Y z)⟫ +
        s*(⟪S (Y z),X z.1⟫ - ⟪z.2,X z.1⟫) := by
    have hh : s • (f (Y z)-X z.1) = z.2 - S (Y z) := by
      rw [smul_sub,show f (Y z) = s⁻¹ • g (Y z) from rfl,smul_inv_smul₀ hs.ne']
      unfold g Y signal
      abel
    change s^2 * ‖f (Y z)-X z.1‖^2 = _
    have hsq : s^2*‖f (Y z)-X z.1‖^2 = ‖s • (f (Y z)-X z.1)‖^2 := by
      rw [norm_smul,Real.norm_of_nonneg hs.le,mul_pow]
    rw [hsq,hh,← real_inner_self_eq_norm_sq]
    have hG : g (Y z) = s • X z.1 + (z.2 - S (Y z)) := by
      unfold g Y signal
      abel
    rw [hG,← inner_sub_left,inner_add_right,real_inner_smul_right,
      inner_sub_left z.2 (S (Y z)) (X z.1)]
    ring
  have hval : s^2 * (∫ z, riskAt X s f z ∂μ.prod γ) =
      s * ∫ z, ⟪S (Y z),X z.1⟫ ∂μ.prod γ := by
    have h₁ := Heat.pair_int hz hv
    have h₂ := Heat.pair_int hu hv
    have h₃ := Heat.pair_int hu hx
    have h₄ := Heat.pair_int hz hx
    rw [← integral_const_mul]
    simp_rw [he]
    rw [integral_add (h₁.sub' h₂) ((h₃.sub' h₄).const_mul s),integral_sub h₁ h₂,
      integral_const_mul,integral_sub h₃ h₄,hm,noise_orthogonal μ hi,sub_zero,sub_self,zero_add]
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans_eq hval

/-- Information between the two positive signal amplitudes controls
the least prediction risk at the larger amplitude. -/
theorem information_risk (hX : Measurable X) (hi : MemLp X 2 μ)
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : RiskFloor μ X b R)
    (hrg : ∀ v ∈ Set.Icc a b, Regression μ (fun x => v • X x)) :
    (b^2-a^2)*R ≤ 2*Smoothed.entropy μ (fun z => b • X z) -
      2*Smoothed.entropy μ (fun z => a • X z) := by
  let C := ∫ z : Ω × E, ‖X z.1‖^2 ∂μ.prod γ
  apply support_lower (F := fun u => 2*Smoothed.entropy μ (fun z => u • X z))
    (C := C) hab
  intro u _ v hv huv
  have hp := ha.trans_le hv.1
  have hfloor := degrade μ X hp hv.2 hR
  have hc := risk_pair μ hi hp hfloor (hrg v hv)
  have hs := support μ (hX.const_smul v) (hX.const_smul u)
    (hi.const_smul v) (hi.const_smul u) (hrg v hv).lp
  change 2*Smoothed.entropy μ (fun z => u • X z) -
      2*Smoothed.entropy μ (fun z => v • X z) ≤
      2 * (∫ z, ⟪Mixture.score (μ.map (fun x => v • X x)) (signal X v z),
        u • X z.1 - v • X z.1⟫ ∂μ.prod γ) +
      ∫ z : Ω × E, ‖u • X z.1 - v • X z.1‖^2 ∂μ.prod γ at hs
  simp only [← sub_smul,real_inner_smul_right,integral_const_mul,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hs
  have hl := mul_le_mul_of_nonpos_left hc (sub_nonpos.mpr huv)
  unfold C
  linarith only [hs,hl]

end Six.OutputError
