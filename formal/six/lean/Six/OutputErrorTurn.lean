import Six.OutputErrorConditional
import Six.OutputErrorPosterior

/-! # Coupling two heat levels of the same conditional experiment

An orthogonal change of the two standard noises preserves the whole
experiment, including the side observation and the latent input.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] (e : OrthonormalBasis ι ℝ E)
    (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B Ω) [IsMarkovKernel K]
    {s t : ℝ}

local notation "γ" => stdGaussian E
local notation "P" => experiment ν K E
local notation "D" => B × Ω × E

omit [IsProbabilityMeasure ν] in
theorem experiment_assoc [SFinite ν] :
    MeasurePreserving MeasurableEquiv.prodAssoc ((ν ⊗ₘ K).prod γ) P := by
  refine ⟨MeasurableEquiv.measurable _,?_⟩
  have he : K.prod (Kernel.const B γ) = K ⊗ₖ Kernel.const (B × Ω) γ := by
    ext b A hA
    rw [Kernel.prod_apply,Kernel.const_apply,Measure.prod_apply hA,Kernel.compProd_apply hA]
    rfl
  rw [experiment,he,← Measure.compProd_const,Measure.compProd_assoc']

def rotateFresh (s t : ℝ) (z : D × E) :=
  let n := noises s (t-s) (z.1.2.2,z.2)
  ((z.1.1,z.1.2.1,n.1),n.2)

include e in
theorem rotateFresh_law (hs : 0 < s) (hst : s < t) :
    MeasurePreserving (rotateFresh s t) ((P).prod γ) ((P).prod γ) := by
  have h₁ := (experiment_assoc (E := E) ν K).prod (MeasurePreserving.id γ)
  have h₂ := measurePreserving_prodAssoc (ν ⊗ₘ K) γ γ
  have h₃ := (MeasurePreserving.id (ν ⊗ₘ K)).prod (noises_law e hs (sub_pos.mpr hst))
  have hi := (experiment_assoc (E := E) ν K).symm.prod (MeasurePreserving.id γ)
  exact h₁.comp (h₂.symm.comp (h₃.comp (h₂.comp hi)))

def warm (s t : ℝ) (z : D × E) := (rotateFresh s t z).1

include e in
theorem warm_law (hs : 0 < s) (hst : s < t) :
    MeasurePreserving (warm s t) ((P).prod γ) P :=
  measurePreserving_fst.comp (rotateFresh_law e ν K hs hst)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] [MeasurableSpace B] in
theorem warm_eq (z : D × E) :
    (warm s t z).2.2 = (√s/√t) • z.1.2.2 + (√(t-s)/√t) • z.2 := by
  simp only [warm,rotateFresh,noises,add_sub_cancel]

theorem fresh_zero {G : D → E} (hg : MemLp G 2 P) :
    (∫ z, ⟪z.2,G z.1⟫ ∂(P).prod γ) = 0 := by
  have he : (∫ z, ⟪G z.1,z.2⟫ ∂(P).prod γ) = ⟪∫ w, G w ∂P, ∫ z,z ∂γ⟫ :=
    integral_prod_bilin (innerSL ℝ) (hg.integrable (by norm_num)) IsGaussian.integrable_id
  rw [integral_id_stdGaussian,inner_zero_right] at he
  exact (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)).trans he

include e in
theorem innovation_pair (hs : 0 < s) (hst : s < t) {G : D → E} (hg : MemLp G 2 P) :
    (∫ z, ⟪(rotateFresh s t z).2,G (warm s t z)⟫ ∂(P).prod γ) = 0 := by
  have he : MemLp (fun z : D × E => z.2) 2 ((P).prod γ) :=
    IsGaussian.memLp_two_id.comp_snd P
  exact ((rotateFresh_law e ν K hs hst).hasLaw.integral_comp
    (Heat.pair_int he (hg.comp_fst γ)).aestronglyMeasurable).trans (fresh_zero ν K hg)

end Six.OutputError
