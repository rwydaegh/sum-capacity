import Six.LowAxes
import Six.LowHeating
import Six.LowDisintegrate
import Six.TerminalScore
import Six.HeatBlocksLaw
import Six.CostLow

/-!
# Interpreting the entropy loss of the selected coordinates

Retain the complementary coordinates first. Masking the selected
signal leaves their Gaussian noise independent of that first reading.
The masked divergence is therefore the marginal divergence. The chain
rule identifies the difference as a conditional Gaussian divergence.
-/

noncomputable section
namespace Six.LowConditional

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel Letters.Entropy
open Finset Real HeatBlocks
open scoped ENNReal ProbabilityTheory

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype κ] {n : ℕ} (e : OrthonormalBasis κ ℝ (Space n))
    (p : Law ι) (V : ι → Space n) (Q : κ → ℝ)

section Product

variable {a b : ℕ} (g : Space n ≃ᵐ Space a × Space b)
    (ρ : Measure (Space a)) (ν : Measure (Space b))
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (T : κ → ℝ)

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] in
private theorem pair_map (hg : ∀ x y, g (x+y) = g x + g y)
    (h : (gaussian e T).map g = ρ.prod ν) :
    (law e p V T).map g =
      (p.dist.prod (ρ.prod ν)).map (fun z => g (V z.1) + z.2) := by
  let f (z : ι × Space n) := V z.1 + rootMap e T z.2
  let F (z : ι × Space a × Space b) := g (V z.1) + z.2
  have hf : Measurable f := ((measurable_of_finite V).comp measurable_fst).add
    ((rootMap e T).continuous.measurable.comp measurable_snd)
  have hF : Measurable F :=
    ((measurable_of_finite (g ∘ V)).comp measurable_fst).add measurable_snd
  have hm : MeasurePreserving (g ∘ rootMap e T) (stdGaussian (Space n)) (ρ.prod ν) := by
    refine ⟨g.measurable.comp (rootMap e T).continuous.measurable, ?_⟩
    rw [← Measure.map_map g.measurable (rootMap e T).continuous.measurable]
    exact h
  have hp := (MeasurePreserving.id p.dist).prod hm
  rw [law, Measure.map_map g.measurable hf, ← hp.map_eq, Measure.map_map hF hp.measurable]
  congr 1
  funext z
  exact hg _ _

private theorem pair_fst (hg : ∀ x y, g (x+y) = g x + g y)
    (h : (gaussian e T).map g = ρ.prod ν) :
    ((law e p V T).map g).fst =
      (p.dist.prod ρ).map (fun z => (g (V z.1)).1 + z.2) := by
  have hm : Measurable (fun z : ι × Space a × Space b => g (V z.1) + z.2) :=
    ((measurable_of_finite (g ∘ V)).comp measurable_fst).add measurable_snd
  have hu : Measurable (fun z : ι × Space a => (g (V z.1)).1 + z.2) :=
    ((measurable_of_finite (fun i => (g (V i)).1)).comp measurable_fst).add measurable_snd
  have he := Measure.map_prod_map p.dist (ρ.prod ν) measurable_id measurable_fst
  rw [Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul] at he
  rw [pair_map e p V g ρ ν T hg h, Measure.fst, Measure.map_map measurable_fst hm,
    he, Measure.map_map hu (measurable_id.prodMap measurable_fst)]
  rfl

private theorem mask_prod (hg : ∀ x y, g (x+y) = g x + g y)
    (h : (gaussian e T).map g = ρ.prod ν) (W : ι → Space n)
    (hw : ∀ i, g (W i) = ((g (V i)).1,0)) :
    (law e p W T).map g = ((law e p V T).map g).fst.prod ν := by
  let f (z : ι × Space a) := (g (V z.1)).1 + z.2
  have hf : Measurable f :=
    ((measurable_of_finite (fun i => (g (V i)).1)).comp measurable_fst).add measurable_snd
  have hm : Measurable (fun z : ι × Space a × Space b => g (W z.1) + z.2) :=
    ((measurable_of_finite (g ∘ W)).comp measurable_fst).add measurable_snd
  have he := Measure.map_prod_map (p.dist.prod ρ) ν hf measurable_id
  rw [Measure.map_id] at he
  rw [pair_map e p W g ρ ν T hg h, pair_fst e p V g ρ ν T hg h,
    ← Measure.prodAssoc_prod, Measure.map_map hm MeasurableEquiv.prodAssoc.measurable, he]
  congr 1
  funext z
  change g (W z.1.1) + (z.1.2,z.2) = (f z.1,z.2)
  rw [hw]
  exact Prod.ext rfl (zero_add _)

end Product

open LowAxes LowDisintegrate TerminalSegment

variable [DecidableEq κ] (A : Finset κ) (T : κ → ℝ)

/-- The first coordinate is the complementary reading. The second
coordinate is the observation of the selected axes. -/
def joint := (law e p V T).map (LowAxes.split e A)

instance joint_probability : IsProbabilityMeasure (joint e p V A T) :=
  (Measure.isProbabilityMeasure_map_iff (LowAxes.split e A).measurable.aemeasurable).mpr
    inferInstance

theorem joint_eq :
    joint e p V A T = (p.dist.prod ((block Aᶜ T).prod (block A T))).map
      (fun z => LowAxes.split e A (V z.1) + z.2) :=
  pair_map e p V _ _ _ T (split_add e A) (factor e A T)

theorem joint_fst :
    (joint e p V A T).fst =
      (p.dist.prod (block Aᶜ T)).map (fun z => FrameLabel.project e Aᶜ (V z.1) + z.2) :=
  pair_fst e p V _ _ _ T (split_add e A) (factor e A T)

theorem masked_joint :
    joint e p (mask e V A) A T = (joint e p V A T).fst.prod (block A T) :=
  mask_prod e p V _ _ _ T (split_add e A) (factor e A T) _
    (fun i => split_mask e A (V i))

theorem joint_kl (ht : ∀ i, 0 < T i) (hq : ∀ i, 0 < Q i + T i) :
    klDiv (joint e p V A T)
      ((block Aᶜ (fun i => Q i + T i)).prod (block A (fun i => Q i + T i))) =
      ENNReal.ofReal (D e p V Q T / 2) := by
  rw [← factor, joint, ← Channel.kl_rearrange, D_kl e p V Q T ht hq]

omit [Fintype κ] in
private theorem masked_pos (ht : ∀ i, 0 < T i) (hq : ∀ i, 0 < Q i + T i) (i : κ) :
    0 < rest Q A i + T i := by
  unfold rest
  split
  · rw [zero_add]
    exact ht i
  · exact hq i

theorem marginal_kl (ht : ∀ i, 0 < T i) (hq : ∀ i, 0 < Q i + T i) :
    klDiv (joint e p V A T).fst (block Aᶜ (fun i => Q i + T i)) =
      ENNReal.ofReal (D e p (mask e V A) (rest Q A) T / 2) := by
  have hh := joint_kl e p (mask e V A) (rest Q A) A T ht (masked_pos Q A T ht hq)
  have hc : block Aᶜ (fun i => rest Q A i + T i) = block Aᶜ (fun i => Q i + T i) :=
    block_congr _ fun i hi => by rw [rest, ite_eq_right (mem_compl.mp hi)]
  have ha : block A (fun i => rest Q A i + T i) = block A T :=
    block_congr _ fun i hi => by rw [rest, ite_eq_left hi, zero_add]
  rw [masked_joint, hc, ha, ← Measure.compProd_const, ← Measure.compProd_const,
    klDiv_compProd_left] at hh
  exact hh

/-- All axes may have distinct heat and reference variance. -/
theorem conditional_kl (ht : ∀ i, 0 < T i) (hq : ∀ i, 0 < Q i + T i) :
    conditionalKL (joint e p V A T) (block A (fun i => Q i + T i)) =
      ENNReal.ofReal (TerminalSegment.conditional e p V Q T A / 2) := by
  have hf := joint_kl e p V Q A T ht hq
  have hp := D_nonneg e p (mask e V A) (rest Q A) T ht (masked_pos Q A T ht hq)
  rw [conditionalKL_sub _ (block Aᶜ (fun i => Q i + T i)) _
    (hf.trans_ne ENNReal.ofReal_ne_top), hf, marginal_kl e p V Q A T ht hq,
    TerminalSegment.conditional, sub_div, ENNReal.ofReal_sub _ (div_nonneg hp (by norm_num))]


variable {b : ℝ}

theorem divergence_eq (ht : ∀ i, 0 < T i) (hq : ∀ i, 0 < Q i + T i)
    (hb : ∀ i ∈ A, Q i + T i = b) :
    CostLow.divergence (joint e p V A T) b =
      ENNReal.ofReal (TerminalSegment.conditional e p V Q T A / 2) := by
  have he := conditional_kl e p V Q A T ht hq
  rw [block_normal A _ hb, conditionalKL_eq] at he
  exact he

theorem finite (ht : ∀ i, 0 < T i) (hq : ∀ i, 0 < Q i + T i)
    (hb : ∀ i ∈ A, Q i + T i = b) :
    conditionalKL (joint e p V A T) (GaussianInputs.normal (Fintype.card A) b) ≠ ∞ := by
  rw [conditionalKL_eq]
  exact (divergence_eq e p V Q A T ht hq hb).trans_ne ENNReal.ofReal_ne_top

theorem normal (ht : ∀ i, 0 < T i) (hq : ∀ i, 0 < Q i + T i)
    (hb : ∀ i ∈ A, Q i + T i = b) :
    2 * (conditionalKL (joint e p V A T) (GaussianInputs.normal (Fintype.card A) b)).toReal =
      TerminalSegment.conditional e p V Q T A := by
  have he := conditional_kl e p V Q A T ht hq
  rw [block_normal A _ hb] at he
  have h₀ : 0 ≤ TerminalSegment.conditional e p V Q T A :=
    (TerminalScore.weighted e p V Q A T ht hq).1
  rw [he, ENNReal.toReal_ofReal (div_nonneg h₀ (by norm_num))]
  ring

theorem unit {p₀ : ℝ} (hq : ∀ i, 0 ≤ Q i) (hp : ∀ i ∈ A, Q i = p₀) :
    2 * (conditionalKL (joint e p V A (fun _ => 1))
      (GaussianInputs.normal (Fintype.card A) (1+p₀))).toReal =
        TerminalScore.T1 e p V Q A :=
  normal e p V Q A _ (fun _ => one_pos) (fun i => add_pos_of_nonneg_of_pos (hq i) one_pos)
    (fun i hi => by rw [hp i hi, add_comm])

/-- The selected and complementary readings use independent isotropic
noises when each block has its own constant heat. -/
theorem two_heats {u t : ℝ} (ho : ∀ i ∈ Aᶜ, T i = u) (hi : ∀ i ∈ A, T i = t) :
    joint e p V A T =
      (p.dist.prod ((GaussianInputs.normal (Fintype.card (↥(Aᶜ : Finset κ))) u).prod
        (GaussianInputs.normal (Fintype.card A) t))).map
          (fun z => (FrameLabel.project e Aᶜ (V z.1) + z.2.1,
            FrameLabel.project e A (V z.1) + z.2.2)) := by
  rw [joint_eq, block_normal _ _ ho, block_normal _ _ hi]
  rfl

end Six.LowConditional
