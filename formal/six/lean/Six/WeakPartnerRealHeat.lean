import Six.MeanDegradeWord
import Six.CrossWeakAllocation

/-! Adding the last increment to the high marginal gives the image
of the terminal observation at heat two. The same image sends its
Gaussian reference to the required isotropic law. -/

noncomputable section
namespace Six.WeakPartnerReal

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real AngleGeometry AngleBridge CrossWeak Comparison
open scoped ENNReal

variable {m n : ℕ} (f : Fin m ↪ Fin n) (b : Heats)
local notation "s" => √(exp 1 * b.ell)

def project (u : Space n) : Space m := s • select f u

theorem project_normal {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (project f b) (normal n t) (normal m (exp 1 * b.ell * t)) := by
  have hh := select_normal f
  have hs : MeasurePreserving (select f) (normal n t) (normal m t) := by
    refine ⟨hh.measurable,?_⟩
    erw [normal,normal,Measure.map_map hh.measurable (by fun_prop),← hh.map_eq,
      Measure.map_map (by fun_prop) hh.measurable]
    rfl
  have he := (GaussianInputs.scale (n := m) (s) ht).comp hs
  rw [sq_sqrt (mul_pos (exp_pos _) b.ell_pos).le] at he
  exact he

theorem project_meas : Measurable (project f b) := (project_normal f b zero_le_one).measurable

variable (μ : Measure (Space n)) [IsProbabilityMeasure μ]

theorem project_heat :
    (heat μ 1 2).map (project f b) = heat (μ.map (project f b)) 1 (2 * exp 1 * b.ell) := by
  have hh := project_normal f b zero_le_two
  rw [show exp 1 * b.ell * 2 = 2 * exp 1 * b.ell by ring] at hh
  have hp := ((project_meas f b).measurePreserving μ).prod hh
  have ha (l : ℕ) : Measurable (fun z : Space l × Space l => (1:ℝ) • z.1 + z.2) := by fun_prop
  rw [MeanDegrade.heat_eq, MeanDegrade.heat_eq, ← hp.map_eq,
    Measure.map_map (ha m) hp.measurable, Measure.map_map (project_meas f b) (ha n)]
  congr 1
  funext z
  change project f b ((1:ℝ) • z.1 + z.2) = (1:ℝ) • project f b z.1 + project f b z.2
  rw [one_smul, one_smul, project, project, project, ← smul_add]
  rfl

theorem project_heats :
    ((((μ.map (project f b)).prod (normal m b.d)).map (fun z => z.1 + z.2)).prod
      (normal m (added b))).map (fun z => z.1 + z.2) = (heat μ 1 2).map (project f b) := by
  let : IsProbabilityMeasure (μ.map (project f b)) :=
    (Measure.isProbabilityMeasure_map_iff (project_meas f b).aemeasurable).mpr inferInstance
  have he := MeanDegrade.heat_comp (μ.map (project f b)) 1 1
    (MeanDegrade.d_pos b).le (added_pos b).le
  rw [show (1:ℝ)^2 * b.d + added b = 2 * exp 1 * b.ell by unfold added; ring,
    one_mul, ← project_heat, MeanDegrade.heat_eq, MeanDegrade.heat_eq] at he
  simpa only [one_smul] using he

theorem project_bound (hi : Integrable (fun z => ‖z‖^2) μ) :
    klDiv ((heat μ 1 2).map (project f b)) (normal m (3 * exp 1 * b.ell)) ≤
      ENNReal.ofReal ((AngleBridge.terminal μ)/2) := by
  have hp := project_normal f b (by norm_num : (0:ℝ) ≤ 3)
  rw [show exp 1 * b.ell * 3 = 3 * exp 1 * b.ell by ring] at hp
  have hg : GaussianList.gaussian (Space n) 3 = normal n 3 :=
    GaussianList.gaussian_eq_map _ (by norm_num)
  have hf : klDiv (heat μ 1 2) (normal n 3) ≠ ∞ := by
    rw [← hg, kl_heat _ _ (by norm_num) (by norm_num)]
    exact (kl_unit hi _ (by norm_num)).1
  change _ ≤ ENNReal.ofReal ((2 * (klDiv (heat μ 1 2)
    (GaussianList.gaussian (Space n) 3)).toReal)/2)
  rw [hg, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), ENNReal.ofReal_toReal hf,
    ← hp.map_eq]
  exact klDiv_map_le _ _ hp.measurable

end Six.WeakPartnerReal
