import Six.OutputSecondDisclose
import Six.OutputSecondRemove

/-! The retained high coordinates form an ordinary noisy word.
Its law determines both its full entropy and the reference-moment
formulas on any orthogonal pair of output blocks. -/

noncomputable section
namespace Six.OutputSecond

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (x y : Word n) (e : OrthonormalBasis κ ℝ (Space n)) (A : Finset κ)
    (a : ℝ) {g : ℝ}

local notation "r" => Fintype.card (Aᶜ : Finset κ)
local notation "W" => FrameLabel.project e Aᶜ

def projected : Word r where
  I := x.I
  p := x.p
  X i := W (x.X i)
  centered := by simp only [← map_smul,← map_sum,x.centered,map_zero]

theorem projected_law (g : ℝ) :
    (LowConditional.joint e x.p x.X A (fun _ => g)).fst = (projected x e A).law g := by
  rw [LowConditional.joint_fst,LowAxes.block_normal _ _ (q := g) (fun _ _ => rfl)]
  exact (Noisy.law_index (projected x e A) g).map_eq

theorem high_marginal (ha : a^2 = g) (θ : ℝ) :
    (pilot x y e A a θ).snd = (projected (x.join y a) e A).law g := by
  have hm := measured_measurable x e A a
  have hz : Measurable (fun z : Space n × x.I =>
      FrameLabel.project e A (x.X z.2) + a • FrameLabel.project e A z.1) :=
    ((measurable_of_finite (FrameLabel.project e A ∘ x.X)).comp measurable_snd).add
      (((FrameLabel.project e A).continuous_of_finiteDimensional.measurable.comp
        measurable_fst).const_smul a)
  rw [← projected_law,← receiver_joint x y e A a ha, Measure.fst_map_prodMk hm hz,pilot,
    HeatShift.observation_snd _ ((measurable_of_finite _).comp measurable_snd) hm]

theorem projected_H (g : ℝ) :
    highH x y e A a g = (projected (x.join y a) e A).H g := by
  simp only [highH, Heat.H, Word.H, projected, Space, finrank_euclideanSpace_fin]

end Six.OutputSecond

namespace Six.OutputSecond
open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {k m n : ℕ}
    (μ : Measure Ω) {g : ℝ}
    (x : Word k) {B : Ω → Space m} {A : Ω → Space n}
    (F : Space k ≃ᵐ Space m × Space n)

theorem split_moment (hg : 0 < g) (hb : Measurable B) (ha : Measurable A)
    (hn : ∀ z, ‖(F z).1‖^2 + ‖(F z).2‖^2 = ‖z‖^2)
    (hj : (x.law g).map F = μ.map (fun ω => (B ω,A ω))) :
    MemLp B 2 μ ∧ MemLp A 2 μ ∧
      (∫ ω, ‖B ω‖^2 ∂μ) + (∫ ω, ‖A ω‖^2 ∂μ) = x.energy + k*g := by
  let f := fun z : Space m × Space n => ‖z.1‖^2 + ‖z.2‖^2
  have hf : Measurable f := by unfold f; fun_prop
  have h : Integrable f ((x.law g).map F) := by
    rw [integrable_map_measure hf.aestronglyMeasurable F.measurable.aemeasurable]
    exact (x.law_integrable g).congr (Filter.Eventually.of_forall fun z => (hn z).symm)
  rw [hj,integrable_map_measure hf.aestronglyMeasurable (hb.prodMk ha).aemeasurable] at h
  have h₁ : Integrable (fun ω => ‖B ω‖^2) μ := h.mono'
    (by fun_prop) (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : Integrable (fun ω => ‖A ω‖^2) μ := h.mono'
    (by fun_prop) (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨(memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mpr h₁,
    (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mpr h₂,?_⟩
  have he := congrArg (fun M => ∫ z, f z ∂M) hj
  rw [integral_map F.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_map (hb.prodMk ha).aemeasurable hf.aestronglyMeasurable] at he
  rw [← integral_add h₁ h₂, ← x.law_moment hg.le]
  exact he.symm.trans (integral_congr_ae (Filter.Eventually.of_forall hn))

theorem split_output (hg : 0 < g) (hb : Measurable B) (ha : Measurable A) (hs : k = m+n)
    (hn : ∀ z, ‖(F z).1‖^2 + ‖(F z).2‖^2 = ‖z‖^2)
    (hf : (normal k g).map F = (normal m g).prod (normal n g))
    (hj : (x.law g).map F = μ.map (fun ω => (B ω,A ω))) :
    MemLp B 2 μ ∧ MemLp A 2 μ ∧
    klDiv (μ.map (fun ω => (B ω,A ω))) ((normal m g).prod (normal n g)) ≠ ∞ ∧
    pairH μ B A g g = x.H g := by
  obtain ⟨hb',ha',he⟩ := split_moment μ x F hg hb ha hn hj
  have hk := kl_rearrange (x.law g) (normal k g) F
  rw [hj,hf] at hk
  refine ⟨hb',ha',hk.symm.trans_ne (x.kl_ne_top hg hg),?_⟩
  have hd := x.D_eq hg hg
  rw [Word.D,← he] at hd
  rw [pairH,← hk]
  have hc : (k : ℝ) = (m : ℝ) + n := by exact_mod_cast hs
  rw [hc,add_div] at hd
  linarith only [hd]

end Six.OutputSecond
