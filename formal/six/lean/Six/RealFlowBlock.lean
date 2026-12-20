import Six.RealFlowBasic
import Six.EntranceRealSquare
import Mathlib.MeasureTheory.Function.L2Space

/-! Block vectors on arbitrary couplings. Restrict coordinates to a row
and pull the random variables back by a map of the given law. Norms,
pairings and relative-score energies can be computed before pullback. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

variable {κ Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {p : Ξ → Ω}

abbrev Blocks (κ : Type) (ν : Measure Ξ) := PiLp 2 (fun _ : κ => Lp ℝ 2 ν)

structure Family (κ : Type) (μ : Measure Ω) where
  val : κ → Ω → ℝ
  lp : ∀ j, MemLp (val j) 2 μ

namespace Family

variable (f g : Family κ μ) (row : κ → Option Bool) (hp : HasLaw p μ ν)

def pull (l : Bool) : Blocks κ ν :=
  WithLp.toLp 2 fun j => if row j = some l then
    (hp.memLp_comp (f.lp j)).toLp (f.val j ∘ p) else 0

def diff (c : ℝ) : Family κ μ where
  val j w := f.val j w - c * g.val j w
  lp j := (f.lp j).sub ((g.lp j).const_mul c)

def plus : Family κ μ where
  val j w := f.val j w + g.val j w
  lp j := (f.lp j).add (g.lp j)

theorem pull_diff (l : Bool) (c : ℝ) :
    (f.diff g c).pull row hp l = f.pull row hp l - c • g.pull row hp l := by
  apply PiLp.ext
  intro j
  by_cases hj : row j = some l
  · simp only [pull,PiLp.sub_apply,PiLp.smul_apply,WithLp.ofLp_toLp,hj,ite_true]
    rfl
  · simp [pull,hj]

theorem pull_plus (l : Bool) :
    (f.plus g).pull row hp l = f.pull row hp l + g.pull row hp l := by
  apply PiLp.ext
  intro j
  by_cases hj : row j = some l
  · simp only [pull,PiLp.add_apply,WithLp.ofLp_toLp,hj,ite_true]
    rfl
  · simp [pull,hj]

theorem pull_scale (l : Bool) (c : ℝ)
    (he : ∀ j, row j = some l → ∀ w, f.val j w = c * g.val j w) :
    f.pull row hp l = c • g.pull row hp l := by
  apply PiLp.ext
  intro j
  by_cases hj : row j = some l
  · change (if row j = some l then (hp.memLp_comp (f.lp j)).toLp _ else 0) =
      c • (if row j = some l then (hp.memLp_comp (g.lp j)).toLp _ else 0)
    rw [ite_eq_left hj,ite_eq_left hj,← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun w => he j hj (p w))
  · simp [pull,hj]

variable [Fintype κ]

theorem inner_pull (l : Bool) :
    ⟪f.pull row hp l, g.pull row hp l⟫ =
      ∑ j ∈ univ.filter (fun j => row j = some l), ∫ w, f.val j w * g.val j w ∂μ := by
  rw [PiLp.inner_apply,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : row j = some l
  · simp only [pull,WithLp.ofLp_toLp,hj,ite_true,L2.inner_def,Real.inner_apply]
    have hi := (f.lp j).integrable_mul (g.lp j)
    refine Eq.trans ?_ (hp.integral_comp hi.aestronglyMeasurable)
    refine integral_congr_ae ?_
    filter_upwards [(hp.memLp_comp (f.lp j)).coeFn_toLp,
      (hp.memLp_comp (g.lp j)).coeFn_toLp] with w hw hw'
    rw [hw,hw']
    rfl
  · simp [pull,hj]

theorem norm_pull (l : Bool) :
    ‖f.pull row hp l‖^2 =
      ∑ j ∈ univ.filter (fun j => row j = some l), ∫ w, f.val j w ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,inner_pull]
  simp only [sq]

end Family

structure Samples (κ : Type) (μ : Measure Ω) where
  S : Family κ μ
  F : Family κ μ
  Q : Family κ μ
  Z : Family κ μ

namespace Samples

variable [Fintype κ] (x : Samples κ μ) (row : κ → Option Bool) (hp : HasLaw p μ ν)

def scores (l : Bool) : Scores (Blocks κ ν) where
  S := x.S.pull row hp l
  F := x.F.pull row hp l
  Q := x.Q.pull row hp l
  Z := x.Z.pull row hp l

theorem relative (l : Bool) (T : ℝ) :
    ‖(x.scores row hp l).relative T‖^2 =
      ∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, (x.F.val j w - T⁻¹ * x.Z.val j w)^2 ∂μ := by
  change ‖x.F.pull row hp l - T⁻¹ • x.Z.pull row hp l‖^2 = _
  rw [← Family.pull_diff, Family.norm_pull]
  rfl

theorem moments (l : Bool) (B A n T eZ eQ : ℝ)
    (hr : (∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, x.S.val j w * x.F.val j w ∂μ) =
      ∑ j ∈ univ.filter (fun j => row j = some l), ∫ w, x.S.val j w^2 ∂μ)
    (hc : (∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, x.F.val j w * x.Q.val j w ∂μ) = 0)
    (ht : (∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, x.F.val j w * x.Z.val j w ∂μ) = n)
    (hz : (∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, x.Z.val j w^2 ∂μ) = eZ + n*T)
    (hq : (∑ j ∈ univ.filter (fun j => row j = some l),
        ∫ w, x.Q.val j w^2 ∂μ) = eQ + n*(B-A)) :
    (x.scores row hp l).Moments B A n T eZ eQ := by
  constructor <;> simp only [scores,Family.inner_pull,Family.norm_pull]
  · exact hr
  · exact hc
  · exact ht
  · exact hz
  · exact hq

end Samples
end Six.EntranceReal.RealFlow
