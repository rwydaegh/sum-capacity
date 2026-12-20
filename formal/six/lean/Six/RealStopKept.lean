import Six.RealStopPrice
import Six.EntranceRealKept

/-! The two kept powers in the rescaled trial can be evaluated at the
start of the path. Only their marginal laws are needed, and the gain
of the other sender may have either sign. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters Letters.Channel HeatBlocks FrameCov
  FrameOutput Comparison Finset Real
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {n a : ℕ} (e : OrthonormalBasis ι ℝ (Space n))
    (x y : Word n) (S : ι → ℝ)

local notation "γ" => stdGaussian (Space n)

theorem measured_axis (i : ι) (hs : 0 ≤ S i) :
    Integrable (fun z => ⟪e i,z⟫^2) (HeatBlocks.law e x.p x.X S) ∧
    (∫ z, ⟪e i,z⟫^2 ∂HeatBlocks.law e x.p x.X S) = axisPower x (e i) + S i := by
  have hm : Measurable (fun z : x.I × Space n => x.X z.1 + rootMap e S z.2) :=
    ((measurable_of_finite x.X).comp measurable_fst).add
      ((rootMap e S).continuous.measurable.comp measurable_snd)
  have hn := noise_lp e i
  have hi : Integrable (fun z : x.I × Space n => ⟪e i,x.X z.1 + rootMap e S z.2⟫^2)
      (x.p.dist.prod γ) := by
    have hu : Measurable (fun z : Space n => ⟪e i,z⟫^2) := by fun_prop
    refine (integrable_prod_iff (hu.comp hm).aestronglyMeasurable).mpr ⟨?_,Integrable.of_finite⟩
    filter_upwards with j
    simp only [Function.comp_apply,inner_add_right,rootMap,FineRotation.diag_inner]
    exact ((memLp_const (⟪e i,x.X j⟫)).add (hn.const_mul (√(S i)))).integrable_sq
  have h (u : Space n) :
      (∫ z, ⟪e i,u + rootMap e S z⟫^2 ∂γ) = ⟪e i,u⟫^2 + S i := by
    simp only [inner_add_right,rootMap,FineRotation.diag_inner,add_sq,mul_pow,sq_sqrt hs]
    have h₁ := ((hn.integrable (by norm_num)).const_mul (√(S i))).const_mul (2 * ⟪e i,u⟫)
    have h₂ := hn.integrable_sq.const_mul (S i)
    rw [integral_add ((integrable_const _).fun_add h₁) h₂,integral_add (integrable_const _) h₁,
      integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
      integral_const_mul,noise_mean,noise_second]
    ring
  refine ⟨(integrable_map_measure (by fun_prop) hm.aemeasurable).mpr hi,?_⟩
  rw [HeatBlocks.law,integral_map hm.aemeasurable (by fun_prop),integral_prod _ hi,
    Entropy.Law.integral_dist,axisPower_sum]
  simp only [smul_eq_mul,h,mul_add,sum_add_distrib,← sum_mul,x.p.total,one_mul]

variable (z : ι → Bool × Bool) (k : Constants) (v : Reference) {δ c : ℝ} (hv : Valid v δ)

def startLaw (c : ℝ) :=
  HeatBlocks.law e (x.join y c).p (x.join y c).X (Kept.heated z k v)

def keptSet (s : Bool) := univ.filter (fun i => z i = (s,false))

include hv in
theorem kept_price (s : Bool) (hc : c^2 = v.g) (P : Space n → Space a)
    (hp : Measurable P) (hd : a = (keptSet z s).card)
    (he : ∀ u, ‖P u‖^2 = ∑ i ∈ keptSet z s, ⟪e i,u⟫^2)
    {J : Measure (Space n)} (hJ : J.map P = (startLaw e x y z k v c).map P) :
    Integrable (fun u => ‖P u‖^2) J ∧
    crossTerm a (reference v s false + k.θ) (∫ u, ‖P u‖^2 ∂J) =
      ∑ i, if z i = (s,false) then Kept.term v.g (reference v s false)
        (axisPower x (e i)) (axisPower y (e i)) k.θ else 0 := by
  let V := startLaw e x y z k v c
  have hm : Measurable (fun u : Space a => ‖u‖^2) := by fun_prop
  have h₁ (i : ι) (hi : i ∈ keptSet z s) :
      Integrable (fun u => ⟪e i,u⟫^2) V ∧
      (∫ u, ⟪e i,u⟫^2 ∂V) = axisPower x (e i) + v.g * axisPower y (e i) + (v.g + k.θ) := by
    have hh : Kept.heated z k v i = v.g + k.θ := by
      simp only [Kept.heated, (mem_filter.mp hi).2, Bool.false_eq_true, ite_false]
    have h := measured_axis e (x.join y c) (Kept.heated z k v) i
      (by rw [hh]; exact add_nonneg hv.hg.le k.θ_nonneg)
    rw [join_axis,hc,hh] at h
    exact h
  have h₂ : Integrable (fun u => ‖P u‖^2) V := by
    simp_rw [he]
    exact integrable_finsetSum _ fun i hi => (h₁ i hi).1
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hp.aemeasurable).mp ?_,?_⟩
  · rw [hJ]
    exact (integrable_map_measure hm.aestronglyMeasurable hp.aemeasurable).mpr h₂
  rw [← integral_map hp.aemeasurable hm.aestronglyMeasurable,hJ,
    integral_map hp.aemeasurable hm.aestronglyMeasurable,← sum_filter]
  change crossTerm _ _ (∫ u, ‖P u‖^2 ∂V) = ∑ i ∈ keptSet z s, _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i hi => (h₁ i hi).1),
    sum_congr rfl (fun i hi => (h₁ i hi).2),crossTerm,hd]
  simp only [Kept.term,sum_sub_distrib,sum_add_distrib,← sum_div,sum_const,
    nsmul_eq_mul,mul_one]

end Six.EntranceReal.Stop
