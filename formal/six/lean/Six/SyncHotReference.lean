import Six.LowConditional
import Six.HeatShift
import Six.FineBlockNoise
import Letters.JoinInput
import Mathlib.MeasureTheory.Group.Convolution

/-! Conditional relative entropy in selected coordinates. The side
coordinates may have unequal heat increments. The final unit of heat
pays for a displacement of the whole observation. -/

noncomputable section
namespace Six.SyncHot

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Concatenation LowAxes Real
open scoped ENNReal

section Product
variable {n m : ℕ}

theorem products (P U : Measure (Space n)) (Q V : Measure (Space m))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure U] [IsProbabilityMeasure V] :
    (P.prod Q) ∗ (U.prod V) = (P ∗ U).prod (Q ∗ V) := by
  have ha : MeasurePreserving (fun z : Space n × Space n => z.1 + z.2)
      (P.prod U) (P ∗ U) := ⟨by fun_prop,rfl⟩
  have hb : MeasurePreserving (fun z : Space m × Space m => z.1 + z.2)
      (Q.prod V) (Q ∗ V) := ⟨by fun_prop,rfl⟩
  exact ((ha.prod hb).comp (regroup_law P Q U V)).map_eq

theorem add_normal (n : ℕ) {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    normal n p ∗ normal n t = normal n (p+t) := by
  have he : mix (n := n) 1 = fun z => z.1 + z.2 := by funext z; simp [mix]
  simpa only [Measure.conv,he,one_pow,one_mul] using (mix_law (n := n) 1 hp ht).map_eq

theorem conv_le (P Q R : Measure (Space n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    klDiv (P ∗ R) (Q ∗ R) ≤ klDiv P Q := by
  refine (klDiv_map_le (P.prod R) (Q.prod R) (measurable_fst.add measurable_snd)).trans_eq ?_
  simpa only [Measure.compProd_const] using klDiv_compProd_left P Q (Kernel.const _ R)

end Product

variable {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (Space n)) (S : Finset (Fin n))
    (P Q : Measure (Space n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

local notation "l" => Fintype.card S
local notation "π₀" => LowAxes.split e S

def loss (p : ℝ) := CostLow.divergence (P.map π₀) p

def ref (p : ℝ) := ((P.map π₀).fst.prod (normal l p)).map (π₀).symm

instance split_prob : IsProbabilityMeasure (P.map (LowAxes.split e S)) :=
  (Measure.isProbabilityMeasure_map_iff (π₀).measurable.aemeasurable).mpr inferInstance

instance ref_prob (p : ℝ) : IsProbabilityMeasure (ref e S P p) :=
  (Measure.isProbabilityMeasure_map_iff (π₀).symm.measurable.aemeasurable).mpr inferInstance

omit [IsProbabilityMeasure P] in
theorem split_ref (p : ℝ) :
    (ref e S P p).map π₀ = (P.map π₀).fst.prod (normal l p) := by
  rw [ref,Measure.map_map (π₀).measurable (π₀).symm.measurable,
    MeasurableEquiv.self_comp_symm,Measure.map_id]

theorem loss_eq (p : ℝ) : loss e S P p = klDiv P (ref e S P p) := by
  rw [kl_rearrange P _ π₀,split_ref]
  rfl

omit [IsProbabilityMeasure P] in
theorem split_add_law :
    (P ∗ Q).map π₀ = (P.map π₀) ∗ (Q.map π₀) := by
  have hm : Measurable (fun z : Space n × Space n => z.1 + z.2) := by fun_prop
  rw [Measure.conv,Measure.conv,Measure.map_prod_map _ _ (π₀).measurable (π₀).measurable,
    Measure.map_map (π₀).measurable hm,Measure.map_map (by fun_prop)
      ((π₀).measurable.prodMap (π₀).measurable)]
  exact congrArg (Measure.map · _) (funext fun z => split_add e S z.1 z.2)

variable {p t : ℝ} (T : Fin n → ℝ)

theorem extended (hp : 0 ≤ p) (ht : 0 ≤ t) (hT : ∀ i ∈ S, T i = t) :
    loss e S Q (p+t) ≤ klDiv Q (ref e S P p ∗ HeatBlocks.gaussian e T) := by
  rw [kl_rearrange Q _ π₀,split_add_law e S,split_ref,LowAxes.factor,
    block_normal _ _ hT,products,add_normal _ hp ht,loss,CostLow.divergence,
    ← LowDisintegrate.conditionalKL_eq,LowDisintegrate.chain]
  exact le_add_self

theorem padding (hp : 0 ≤ p) (ht : 0 ≤ t) (hT : ∀ i ∈ S, T i = t) :
    loss e S (P ∗ HeatBlocks.gaussian e T) (p+t) ≤ loss e S P p := by
  rw [loss_eq e S P]
  exact (extended e S P _ T hp ht hT).trans (conv_le _ _ _)

theorem shifted {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → Space n} (hx : Measurable X) (hy : Measurable Y) (hp : 0 ≤ p)
    (hi : Integrable (fun z => ‖Y z - X z‖^2) μ) :
    loss e S ((μ.map Y) ∗ normal n 1) (p+1) ≤
      loss e S (μ.map X) p + ENNReal.ofReal ((∫ z, ‖Y z - X z‖^2 ∂μ)/2) := by
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have he := extended e S (μ.map X) ((μ.map Y) ∗ normal n 1)
    (fun _ => 1) hp zero_le_one (fun _ _ => rfl)
  rw [FineBlock.gaussian_const] at he
  rw [loss_eq e S (μ.map X) p]
  refine he.trans ?_
  simpa only [mul_one,Measure.conv] using HeatShift.shift μ (ref e S (μ.map X) p) hx hy one_pos hi

end Six.SyncHot
