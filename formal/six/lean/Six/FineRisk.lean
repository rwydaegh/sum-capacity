import Six.SplitInfo
import Six.FineGaussian
import Six.HeatScore
import Six.KernelInfo

/-! Prediction of a finite label through a noisy observation.
We use an infimum over estimators, so no regularity of an optimizer
or measurable choice of an optimizer is needed. -/
noncomputable section

namespace Six.FineInformation

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Letters.Channel
  Letters.ShiftLaw Real Finset Six.Label
open scoped RealInnerProductSpace

variable {n : ℕ} {α : Type} [Fintype α] {t u : ℝ}

structure Estimator (n : ℕ) where
  eval : Space n → Space n
  measurable : Measurable eval
  map_lp : ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → Space n}, MemLp f 2 μ → MemLp (fun ω => eval (f ω)) 2 μ

instance : Nonempty (Estimator n) :=
  ⟨⟨fun _ => 0, measurable_const, fun _ => memLp_const _⟩⟩

local notation "γ" => stdGaussian (Space n)
local notation "γ₂" => Measure.prod (stdGaussian (Space n)) (stdGaussian (Space n))

def Estimator.change (f : Estimator n) (a : ℝ) (z : Space n) : Estimator n where
  eval y := f.eval (a • y + z)
  measurable := f.measurable.comp ((measurable_id.const_smul a).add measurable_const)
  map_lp h := f.map_lp ((h.const_smul a).add (memLp_const z))

theorem Estimator.lp (f : Estimator n) (y : Space n) :
    MemLp (fun z => f.eval (y+z)) 2 γ :=
  f.map_lp ((memLp_const y).add IsGaussian.memLp_two_id)

variable (x : Word n) (s : Split x.p α)

/-- The input to the estimator is normalized to unit noise. -/
def risk (t : ℝ) (f : Estimator n) : ℝ :=
  ∑ a, s.weight.prob a * ∑ i, (s.post a).prob i *
    ∫ z, ‖f.eval (units (√t) x.X i + z) - x.μ s a‖^2 ∂γ

def mmse (t : ℝ) : ℝ := ⨅ f, risk x s t f

theorem risk_nonneg (t : ℝ) (f : Estimator n) : 0 ≤ risk x s t f :=
  sum_nonneg fun a _ => mul_nonneg (s.weight.nonneg a)
    (sum_nonneg fun i _ => mul_nonneg ((s.post a).nonneg i)
      (integral_nonneg (fun _ => sq_nonneg _)))

theorem mmse_nonneg (t : ℝ) : 0 ≤ mmse x s t :=
  le_ciInf (risk_nonneg x s t)

theorem mmse_le (t : ℝ) (f : Estimator n) : mmse x s t ≤ risk x s t f :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr (risk_nonneg x s t)⟩ f

private theorem turn_error (y v : Space n) (f : Estimator n)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let k (z : Space n) := ∫ w,
      ‖(f.change a (√(1-a^2) • z)).eval (y+w) - v‖^2 ∂γ
    Integrable k γ ∧ (∫ z, k z ∂γ) = ∫ w, ‖f.eval (a • y + w) - v‖^2 ∂γ := by
  let G := fun z => ‖f.eval (a • y + z) - v‖^2
  have hm : Measurable G :=
    ((f.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).norm.pow_const _
  have hi : Integrable G γ := ((f.lp (a • y)).sub (memLp_const v)).norm.integrable_sq
  have hh := FineGaussian.turn_law (E := Space n) ha ha'
  have hg : Integrable (G ∘ FineGaussian.turn a) γ₂ := by
    apply (integrable_map_measure hm.aestronglyMeasurable hh.measurable.aemeasurable).mp
    rwa [hh.map_eq]
  have he (z w : Space n) :
      ‖(f.change a (√(1-a^2) • z)).eval (y+w)-v‖^2 =
        (G ∘ FineGaussian.turn a) (w,z) := by
    simp [G, Estimator.change, FineGaussian.turn, smul_add, add_assoc]
  dsimp only
  simp_rw [he]
  refine ⟨hg.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hg]
  change (∫ z, G (FineGaussian.turn a z) ∂γ₂) = ∫ w, G w ∂γ
  rw [← integral_map hh.measurable.aemeasurable hm.aestronglyMeasurable, hh.map_eq]

theorem mmse_mono : MonotoneOn (mmse x s) (Set.Ioi 0) := by
  intro t ht u hu htu
  rcases htu.eq_or_lt with rfl|hlt
  · exact le_rfl
  change 0 < t at ht
  change 0 < u at hu
  let a := √t / √u
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one (sqrt_pos.mpr hu)).mpr (Real.sqrt_lt_sqrt ht.le hlt)
  have he (i : x.I) : a • units (√t) x.X i = units (√u) x.X i := by
    rw [units, units, smul_smul, show a * (√t)⁻¹ = (√u)⁻¹ by
      unfold a
      field_simp]
  apply le_ciInf
  intro f
  let F (z : Space n) := f.change a (√(1-a^2) • z)
  let k (l : α) (i : x.I) (z : Space n) :=
    ∫ w, ‖(F z).eval (units (√t) x.X i+w)-x.μ s l‖^2 ∂γ
  have hk (l : α) (i : x.I) : Integrable (k l i) γ ∧
      (∫ z, k l i z ∂γ) = ∫ w, ‖f.eval (units (√u) x.X i+w)-x.μ s l‖^2 ∂γ := by
    rw [← he i]
    exact turn_error _ _ f ha ha'
  have hk' (l : α) : Integrable (fun z => ∑ i, (s.post l).prob i * k l i z) γ :=
    integrable_finsetSum _ fun i _ => (hk l i).1.const_mul _
  have hF : Integrable (fun z => risk x s t (F z)) γ :=
    integrable_finsetSum _ fun l _ => (hk' l).const_mul _
  have h := integral_mono (integrable_const (μ := γ) (mmse x s t)) hF
    (fun z => mmse_le x s t (F z))
  rw [integral_const, probReal_univ, one_smul] at h
  refine h.trans_eq ?_
  unfold risk
  rw [integral_finsetSum _ (fun l _ => (hk' l).const_mul _)]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hk l i).1.const_mul _)]
  exact congrArg (s.weight.prob l * ·) (sum_congr rfl fun i _ => by
    rw [integral_const_mul, (hk l i).2])

end Six.FineInformation
