import Six.MeanCovBasic
import Six.DirectSimMean

/-! Fresh noises on disjoint blocks contribute no mixed second moment.
The two noises may be functions of the same ambient draw. -/

noncomputable section
namespace Six.MeanCov

open MeasureTheory ProbabilityTheory Letters.Channel DirectSim Finset

variable {n m : ℕ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : Ω → Space n} {Y : Ω → Space m} {A : Ξ → Space n} {B : Ξ → Space m}

theorem fresh (hx : Measurable X) (hy : Measurable Y)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ)
    (ha : Measurable A) (hb : Measurable B) (hA : Center ν A) (hB : Center ν B)
    (hh : IndepFun A B ν) :
    cross (μ.prod ν) (fun z => X z.1 + A z.2) (fun z => Y z.1 + B z.2) =
      cross μ X Y := by
  have hx' : MemLp (fun z : Ω × Ξ => X z.1) 2 (μ.prod ν) := hi.comp_fst ν
  have hy' : MemLp (fun z : Ω × Ξ => Y z.1) 2 (μ.prod ν) := hj.comp_fst ν
  have ha' : Center (μ.prod ν) (fun z => A z.2) := hA.pull measurePreserving_snd
  have hb' : Center (μ.prod ν) (fun z => B z.2) := hB.pull measurePreserving_snd
  unfold cross
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
  have h₁ : (∫ z, X z.1 i * B z.2 j ∂μ.prod ν) = 0 := by
    simp_rw [mul_comm (X _ i)]
    exact indep_zero hb'.1 hx' (indepFun_prod hx hb).symm hb'.2 j i
  have h₂ := indep_zero ha'.1 hy' (indepFun_prod hy ha).symm ha'.2 i j
  have h₃ : (∫ z, A z.2 i * B z.2 j ∂μ.prod ν) = 0 := by
    rw [integral_fun_snd (fun z => A z i * B z j),indep_zero hA.1 hB.1 hh hA.2,smul_zero]
  simp only [PiLp.add_apply,add_mul]
  simp only [mul_add]
  rw [integral_add ((product hx' hy' i j).fun_add (product hx' hb'.1 i j))
      ((product ha'.1 hy' i j).fun_add (product ha'.1 hb'.1 i j)),
    integral_add (product hx' hy' i j) (product hx' hb'.1 i j),
    integral_add (product ha'.1 hy' i j) (product ha'.1 hb'.1 i j),
    h₁,h₂,h₃,integral_fun_fst (fun z => X z i * Y z j),probReal_univ,one_smul]
  simp

theorem fresh_law {ρ : Measure (Space n)} {σ : Measure (Space m)}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (hx : Measurable X) (hy : Measurable Y)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ)
    (hA : Center ρ id) (hB : Center σ id)
    (hp : MeasurePreserving (fun z => (A z,B z)) ν (ρ.prod σ)) :
    cross (μ.prod ν) (fun z => X z.1 + A z.2) (fun z => Y z.1 + B z.2) =
      cross μ X Y := by
  have ha : MeasurePreserving A ν ρ := measurePreserving_fst.comp hp
  have hb : MeasurePreserving B ν σ := measurePreserving_snd.comp hp
  exact fresh hx hy hi hj ha.measurable hb.measurable (hA.pull ha) (hB.pull hb)
    ((indepFun_iff_hasLaw_prodMk_prod ha.hasLaw hb.hasLaw).mpr hp.hasLaw)

theorem fresh_right (hx : Measurable X)
    (hi : MemLp X 2 μ) (hj : MemLp Y 2 μ)
    (hb : Measurable B) (hB : Center ν B) :
    cross (μ.prod ν) (fun z => X z.1) (fun z => Y z.1 + B z.2) = cross μ X Y := by
  unfold cross
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
  have hx' : MemLp (fun z : Ω × Ξ => X z.1) 2 (μ.prod ν) := hi.comp_fst ν
  have hy' : MemLp (fun z : Ω × Ξ => Y z.1) 2 (μ.prod ν) := hj.comp_fst ν
  have hb' : Center (μ.prod ν) (fun z => B z.2) := hB.pull measurePreserving_snd
  have h₁ : (∫ z, X z.1 i * B z.2 j ∂μ.prod ν) = 0 := by
    simp_rw [mul_comm (X _ i)]
    exact indep_zero hb'.1 hx' (indepFun_prod hx hb).symm hb'.2 j i
  simp only [PiLp.add_apply,mul_add]
  rw [integral_add (product hx' hy' i j) (product hx' hb'.1 i j),
    h₁,add_zero,integral_fun_fst (fun z => X z i * Y z j),probReal_univ,one_smul]

end Six.MeanCov
