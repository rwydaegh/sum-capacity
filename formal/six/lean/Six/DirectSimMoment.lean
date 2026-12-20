import Six.DirectSimLaw

/-! The weak component of the joint reading has a finite second
moment on any realization of the target distribution. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Finset Comparison
  FrameLabel Frames TerminalRows PilotCharge HeatBlocks
open scoped Classical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    (a c t : ℝ)

local notation "S" => weak d w j
local notation "T" => parts d w (!j)
local notation "l" => Fintype.card S
local notation "m" => Fintype.card T
local notation "p" => Fintype.card (lowSet x d w j v)

theorem target_meas :
    Measurable (fun z : x.I × (Space l × Space m) × Space p =>
      ((weakSignal d w j (x.X z.1) + z.2.1.1, highSignal d w j a c (x.X z.1) + z.2.1.2),
        lowSignal d w j x v (x.X z.1) + z.2.2)) := by
  have hz := measurable_of_finite (fun i => weakSignal d w j (x.X i))
  have hh := measurable_of_finite (fun i => highSignal d w j a c (x.X i))
  have hl := measurable_of_finite (fun i => lowSignal d w j x v (x.X i))
  exact (((hz.comp measurable_fst).add measurable_snd.fst.fst).prodMk
    ((hh.comp measurable_fst).add measurable_snd.fst.snd)).prodMk
    ((hl.comp measurable_fst).add measurable_snd.snd)

instance noises_probability : IsProbabilityMeasure (noises d w j v k b a c t) := by
  unfold noises
  infer_instance

instance target_probability : IsProbabilityMeasure (target d w j x v k b a c t) :=
  (Measure.isProbabilityMeasure_map_iff (target_meas d w j x v a c).aemeasurable).mpr
    inferInstance

theorem weak_moment : Integrable (fun z => ‖z.1.1‖^2) (target d w j x v k b a c t) := by
  let Z (i : x.I) := weakSignal d w j (x.X i)
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => ‖Z i‖)).bddAbove
  have hz : MemLp Z 2 x.p.dist := MemLp.of_bound
    (measurable_of_finite Z).aestronglyMeasurable C (ae_of_all _ fun i => hC (Set.mem_range_self i))
  have hn : MemLp id 2 (gaussian (basis l) (weakHeat d w j v k b)) := by
    unfold gaussian
    exact IsGaussian.memLp_two_id
  have hi := (hz.comp_fst ((noises d w j v k b a c t).prod (normal p 1))).add
    (((hn.comp_fst (gaussian (basis m) (highHeat d w j v k a c t))).comp_fst
      (normal p 1)).comp_snd x.p.dist)
  rw [target,integrable_map_measure (by fun_prop) (target_meas d w j x v a c).aemeasurable]
  exact (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi

section Transfer

variable {l₀ m₀ p₀ : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Space l₀} {X : Ω → Space m₀} {U : Ω → Space p₀}
    {ρ : Measure ((Space l₀ × Space m₀) × Space p₀)}

theorem target_integrable (hz : Measurable Z) (hx : Measurable X) (hu : Measurable U)
    (hlaw : μ.map (fun ω => ((Z ω,X ω),U ω)) = ρ)
    (hi : Integrable (fun z => ‖z.1.1‖^2) ρ) :
    Integrable (fun ω => ‖Z ω‖^2) μ := by
  have hp : MeasurePreserving (fun ω => ((Z ω,X ω),U ω)) μ ρ :=
    ⟨(hz.prodMk hx).prodMk hu,hlaw⟩
  exact hp.integrable_comp_of_integrable hi

end Transfer

end Six.DirectSim
