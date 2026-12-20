import Six.HighExtras

/-! # Two extra observations

One reading uses pilot variance θ. The second uses one unit of
noise. Their signals can be dependent on each other and on the
residual. Their noise increments are independent.
-/

noncomputable section
namespace Six.HighExtras

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs
open scoped ENNReal

variable {Ω A E : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : Measure E) [IsProbabilityMeasure γ]
    {n m : ℕ} {S : Ω → A} {X : Ω → Space n} {Y : Ω → Space m} {V : Ω → E}
    {θ D ε B : ℝ}

def pair (n m : ℕ) (θ : ℝ) := (μ.prod (normal n θ)).prod (normal m 1)

instance pair_prob (n m : ℕ) (θ : ℝ) : IsProbabilityMeasure (pair μ n m θ) := by
  unfold pair
  infer_instance

def tag (S : Ω → A) (X : Ω → Space n) (Y : Ω → Space m)
    (z : (Ω × Space n) × Space m) := ((S z.1.1,X z.1.1+z.1.2),Y z.1.1+z.2)

theorem twice (hs : Measurable S) (hv : Measurable V) (hx : Measurable X) (hy : Measurable Y)
    (ht : 0 < θ) (hi : Integrable (fun ω => ‖X ω‖^2) μ)
    (hj : Integrable (fun ω => ‖Y ω‖^2) μ)
    (h₁ : (∫ ω, ‖X ω‖^2 ∂μ) ≤ ε)
    (h₂ : (∫ ω, ‖Y ω‖^2 ∂μ) ≤ 2*θ*B + 2*ε)
    (h : 2 * loss μ γ S V ≤ ENNReal.ofReal D)
    (hd : 0 ≤ D) :
    2 * loss (pair μ n m θ) γ (tag S X Y) (fun z => V z.1.1) ≤
      ENNReal.ofReal (D+(θ⁻¹+2)*ε+2*θ*B) := by
  have ha := disclose μ γ hs hv hx ht hi
  have hb := disclose (μ.prod (normal n θ)) γ
    (show Measurable (fun z : Ω × Space n => (S z.1,X z.1+z.2)) by fun_prop)
    (hv.comp measurable_fst) (hy.comp measurable_fst) one_pos (hj.comp_fst _)
  have hp : MeasurePreserving Prod.fst (μ.prod (normal n θ)) μ :=
    ⟨measurable_fst, Measure.fst_prod⟩
  have he : (∫ z, ‖(Y ∘ Prod.fst) z‖^2 ∂μ.prod (normal n θ)) = ∫ ω, ‖Y ω‖^2 ∂μ :=
    hp.hasLaw.integral_comp hj.aestronglyMeasurable
  rw [he] at hb
  have hn : 0 ≤ ∫ ω, ‖X ω‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hn' : 0 ≤ ∫ ω, ‖Y ω‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine (mul_le_mul_right (hb.trans (add_le_add ha le_rfl)) (2 : ℝ≥0∞)).trans ?_
  rw [mul_add,mul_add]
  refine (add_le_add (add_le_add h le_rfl) le_rfl).trans ?_
  have htwo (a : ℝ) : 2 * ENNReal.ofReal a = ENNReal.ofReal (2*a) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  rw [htwo,htwo,← ENNReal.ofReal_add hd (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr ht.le)
  rw [show 2*((∫ ω, ‖X ω‖^2 ∂μ)/(2*θ)) = θ⁻¹*(∫ ω, ‖X ω‖^2 ∂μ) by field_simp]
  linarith only [hh,h₂]

end Six.HighExtras
