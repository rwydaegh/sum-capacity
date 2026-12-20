import Six.MeanDegradeEntrance
import Six.MeanDegradeHeat
import Six.MeanDegradePaths

/-! Initial change of reference in the measured frame. The first
coordinate of the joint law is the pilot outside L. The second keeps
all other observations, including the low reading. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs
  Real FrameBridge Frames Comparison PhasePrice HeatBlocks
open scoped ENNReal RealInnerProductSpace Classical

variable {α : Type} [MeasurableSpace α]

theorem heated_moment {n : ℕ} {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (Space n))
    (μ : Measure (Space n × α)) [IsProbabilityMeasure μ] (S : ι → ℝ)
    (hi : Integrable (fun z => ‖z.1‖^2) μ) (i : ι) :
    Integrable (fun z => ⟪e i,z⟫^2) (heated e μ S).fst := by
  let G := HeatBlocks.gaussian e S
  have hx : MemLp Prod.fst 2 μ :=
    (memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable).mpr hi
  have hn : MemLp id 2 G := by
    rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
    unfold G HeatBlocks.gaussian
    rw [integrable_map_measure (by fun_prop) (rootMap e S).continuous.aemeasurable]
    exact (IsGaussian.memLp_two_id (μ := stdGaussian (Space n)) |>.continuousLinearMap_comp
      (rootMap e S)).norm.integrable_sq
  have hy : MemLp (fun z : (Space n × α) × Space n => z.1.1 + z.2) 2 (μ.prod G) :=
    (hx.comp_fst G).add (hn.comp_snd μ)
  have hm : Measurable (fun z : (Space n × α) × Space n => (z.1.1 + z.2,z.1.2)) := by fun_prop
  rw [Measure.fst,heated,FineBlock.blur,Measure.map_map measurable_fst hm,
    integrable_map_measure (by fun_prop) (measurable_fst.comp hm).aemeasurable]
  exact (hy.const_inner (𝕜 := ℝ) (e i)).integrable_sq

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (b : Heats)
    (μ : Measure (Space (count d w j) × α)) [IsProbabilityMeasure μ]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (H : ℝ)

local notation "a" => count d w j
local notation "e" => EuclideanSpace.basisFun (Fin (count d w j)) ℝ
local notation "S" => increment d w j k v b
local notation "J" => heated e μ S

def startReading (o : Observation) : Observation :=
  { o with
    dim := a
    sineSq := sine d w j
    moment := moment e (J).fst
    κ := κ k v b
    ψ₀ := H - 2 * (klDiv μ ((normal a (oldVariance k v)).prod ρ)).toReal
    ψ := H - 2 * (klDiv J ((normal a (newVariance k v b)).prod ρ)).toReal }

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem price_eq (o : Observation) :
    referenceError k v (startReading d w j k v b μ ρ H o) =
      price e (J).fst (fun _ => newVariance k v b) -
        price e (J).fst (fun l => oldVariance k v + (S) l) := by
  rw [price,price,← Finset.sum_sub_distrib]
  simp_rw [variance_sum]
  rfl

variable [StandardBorelSpace α] [Nonempty α]

theorem start {δ : ℝ} (hv : Valid v δ) (f : Frame) (hf : f.B = Frames.B d w)
    (hi : Integrable (fun z => ‖z.1‖^2) μ)
    (hk : klDiv μ ((normal a (oldVariance k v)).prod ρ) ≠ ∞)
    (o : Observation) :
    Start k v f (startReading d w j k v b μ ρ H o) := by
  refine ⟨?_,(κ_pos k v b hv).le,fun i => (sine_bounds d w j i).1,
    fun i => (sine_bounds d w j i).2,(sine_sum d w j).trans hf.symm,
    fun _ => integral_nonneg fun _ => sq_nonneg _⟩
  have hh := heat_reference e μ ρ (fun _ => oldVariance k v) S (fun _ => newVariance k v b)
    (fun _ => old_pos k v hv) (increment_nonneg d w j k v b hv) (fun _ => new_pos k v b hv)
    (heated_moment e μ S hi) (by rwa [FineBlock.gaussian_const]) H
  rw [FineBlock.gaussian_const, FineBlock.gaussian_const] at hh
  rw [price_eq]
  exact hh

end Six.MeanDegrade
