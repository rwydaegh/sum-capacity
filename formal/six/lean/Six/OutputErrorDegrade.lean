import Six.FineRisk

/-! # Prediction from a Gaussian observation with an arbitrary prior

Any lower bound on the risk at the largest signal amplitude also
applies at all smaller positive amplitudes. We add an independent
Gaussian, then average the risk inequality over its realization.
-/

noncomputable section
namespace Six.OutputError

open MeasureTheory ProbabilityTheory Real

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E)

local notation "γ" => stdGaussian E

def signal (s : ℝ) (z : Ω × E) := s • X z.1 + z.2

def riskAt (s : ℝ) (f : E → E) (z : Ω × E) := ‖f (signal X s z) - X z.1‖^2

def RiskFloor (s R : ℝ) :=
  ∀ f : E → E, Measurable f → Integrable (riskAt X s f) (μ.prod γ) →
    R ≤ ∫ z, riskAt X s f z ∂μ.prod γ

theorem degrade {s t R : ℝ} (ht : 0 < t) (hts : t ≤ s)
    (hR : RiskFloor μ X s R) : RiskFloor μ X t R := by
  rcases hts.eq_or_lt with rfl | hts
  · exact hR
  intro f hf hi
  let a := t/s
  have hs := ht.trans hts
  have ha := div_pos ht hs
  have ha' := (div_lt_one hs).mpr hts
  let M := (μ.prod γ).prod γ
  let T (z : (Ω × E) × E) := (z.1.1,FineGaussian.turn a (z.1.2,z.2))
  have hT : MeasurePreserving T M (μ.prod γ) :=
    ((MeasurePreserving.id μ).prod (FineGaussian.turn_law (E := E) ha ha')).comp (measurePreserving_prodAssoc μ γ γ)
  let g (w y : E) := f (a • y + √(1-a^2) • w)
  have hg (w : E) : Measurable (g w) :=
    hf.comp ((measurable_id.const_smul a).add measurable_const)
  have he (z : Ω × E) (w : E) :
      riskAt X t f (T (z,w)) = riskAt X s (g w) z := by
    have hc : a*s = t := div_mul_cancel₀ _ hs.ne'
    simp only [riskAt,T,signal,g,FineGaussian.turn,smul_add,smul_smul,hc,add_assoc]
  have hT' : Integrable (riskAt X t f ∘ T) ((μ.prod γ).prod γ) := by
    have hh : Integrable (riskAt X t f) (M.map T) := by rw [hT.map_eq]; exact hi
    exact (integrable_map_measure hh.aestronglyMeasurable hT.measurable.aemeasurable).mp hh
  have hm := integral_mono_ae (integrable_const (μ := γ) R) hT'.integral_prod_right
    (by
      filter_upwards [hT'.prod_left_ae] with w hw
      simp only [Function.comp_apply,he] at hw ⊢
      exact hR (g w) (hg w) hw)
  rw [integral_const,probReal_univ,one_smul,← integral_prod_symm _ hT'] at hm
  exact hm.trans_eq (hT.hasLaw.integral_comp hi.aestronglyMeasurable)

end Six.OutputError
