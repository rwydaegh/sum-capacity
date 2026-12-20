import Six.HeatBlocksLaw
import Six.Basic

/-! The reference density of the two kept blocks and the value of
its cross entropy. The actual kept law may be correlated. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters Letters.Channel GaussianInputs Real
open scoped ENNReal

variable {a l : ℕ} {u t : ℝ} (hu : 0 < u) (ht : 0 < t)

def pilotPdf (u t : ℝ) (z : Space a × Space l) :=
  GaussianList.pdf u z.1 * GaussianList.pdf t z.2

theorem pilot_meas (u t : ℝ) : Measurable (pilotPdf (a := a) (l := l) u t) :=
  ((GaussianList.continuous_pdf u).measurable.comp measurable_fst).mul
    ((GaussianList.continuous_pdf t).measurable.comp measurable_snd)

include hu ht in
theorem pilot_pos (z : Space a × Space l) : 0 < pilotPdf u t z :=
  mul_pos (GaussianList.pdf_pos hu _) (GaussianList.pdf_pos ht _)

include hu ht in
theorem pilot_density (a l : ℕ) :
    (normal a u).prod (normal l t) = (volume.prod volume).withDensity
      (fun z => ENNReal.ofReal (pilotPdf u t z)) := by
  rw [normal, normal, ← GaussianList.gaussian_eq_map _ hu, ← GaussianList.gaussian_eq_map _ ht,
    GaussianList.gaussian,GaussianList.gaussian,Empirical.output,Empirical.output,
    prod_withDensity (GaussianList.continuous_pdf u).measurable.ennreal_ofReal
      (GaussianList.continuous_pdf t).measurable.ennreal_ofReal]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (GaussianList.pdf_pos hu _).le).symm

include hu in
theorem gaussian_loss (x : Space a) :
    -log (GaussianList.pdf u x) =
      (a * (log (2 * π) + log u) + ‖x‖^2 / u) / 2 := by
  rw [GaussianList.pdf, log_div (exp_pos _).ne' (by unfold GaussianList.mass; positivity),
    log_exp, GaussianList.mass, log_rpow (by positivity), log_mul (by positivity) hu.ne',
    show Module.finrank ℝ (Space a) = a by simp [Space]]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def crossTerm (a : ℕ) (u P : ℝ) := a * log u + P / u - a

include hu in
theorem expected_loss {X : Ω → Space a} (hx : Integrable (fun w => ‖X w‖^2) μ) :
    Integrable (fun w => -log (GaussianList.pdf u (X w))) μ ∧
    2 * (∫ w, -log (GaussianList.pdf u (X w)) ∂μ) =
      crossTerm a u (∫ w, ‖X w‖^2 ∂μ) + a * (1 + log (2 * π)) := by
  simp_rw [gaussian_loss hu]
  refine ⟨((integrable_const _).fun_add (hx.div_const u)).div_const _,?_⟩
  rw [integral_div,integral_add (integrable_const _) (hx.div_const _),integral_const,
    probReal_univ,one_smul,integral_div,crossTerm]
  ring

include hu ht in
theorem pilot_loss {X : Ω → Space a × Space l}
    (ha : Integrable (fun w => ‖(X w).1‖^2) μ)
    (hl : Integrable (fun w => ‖(X w).2‖^2) μ) :
    Integrable (fun w => -log (pilotPdf u t (X w))) μ ∧
    2 * (∫ w, -log (pilotPdf u t (X w)) ∂μ) =
      crossTerm a u (∫ w, ‖(X w).1‖^2 ∂μ) + crossTerm l t (∫ w, ‖(X w).2‖^2 ∂μ) +
        ((a : ℝ) + l) * (1 + log (2 * π)) := by
  obtain ⟨h₁,e₁⟩ := expected_loss hu (X := fun w => (X w).1) ha
  obtain ⟨h₂,e₂⟩ := expected_loss ht (X := fun w => (X w).2) hl
  simp_rw [pilotPdf,log_mul (GaussianList.pdf_pos hu _).ne'
    (GaussianList.pdf_pos ht _).ne',neg_add]
  refine ⟨h₁.fun_add h₂,?_⟩
  rw [integral_add h₁ h₂]
  linear_combination e₁ + e₂

end Six.EntranceReal.Stop
