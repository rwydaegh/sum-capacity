import Six.MeanDegradeHigh
import Six.AngleTerminal
import Letters.PilotParts

/-! The two parts of the high word are the pilot in the sender's own
axes and the conditional mean of its shared coordinates. Their powers
are evaluated in the original experiment. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real AngleGeometry AngleBridge AngleTerminal Comparison FrameCov
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {ι : Type} [Fintype ι] {x : Word n}

theorem projected_energy (x : Word n) (a : ι → Space n) :
    energy (blockLaw x a) = ∑ i, axisPower x (a i) := by
  rw [energy, blockLaw, integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq, axisPower_integral]
  exact integral_finsetSum _ (fun i _ => Integrable.of_finite)

section Projection
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : MeasurableSpace Ω} {X : Ω → Space n}

theorem conditional_energy (hl : l ≤ mΩ) (hx : MemLp X 2 μ) :
    (∫ ω, ‖μ[X | l] ω‖^2 ∂μ) =
      (∫ ω, ‖X ω‖^2 ∂μ) - ∫ ω, ‖X ω-μ[X | l] ω‖^2 ∂μ := by
  let M := μ[X | l]
  have hm : MemLp M 2 μ := hx.condExp (by norm_num)
  have hi {Y : Ω → Space n} (hy : MemLp Y 2 μ) : Integrable (fun ω => ⟪M ω,Y ω⟫) μ :=
    (hm.norm.integrable_mul hy.norm).mono'
      (hm.aestronglyMeasurable.inner hy.aestronglyMeasurable)
      (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  have he := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
    (show StronglyMeasurable[l] M from stronglyMeasurable_condExp) (hi hx)
    (hx.integrable (by norm_num))
  have ho : (∫ ω, ⟪M ω, (X-M) ω⟫ ∂μ) = 0 := by
    simp only [Pi.sub_apply,inner_sub_right]
    rw [integral_sub (hi hx) (hi hm),sub_eq_zero,
      ← integral_condExp hl (f := fun ω => ⟪M ω,X ω⟫)]
    exact integral_congr_ae he
  let : MeasurableSpace Ω := mΩ
  have hh := Pilot.split_energy hm (hx.sub hm) ho 1
  simp only [Pi.sub_apply, one_smul,add_sub_cancel,one_pow,one_mul] at hh
  exact eq_sub_iff_add_eq.mpr hh.symm

end Projection

variable (e : Experiment x ι) (k : Constants) (v : Reference) (a : ι → Space n)
    (b : Heats)

local notation "X" => axes x e.shared ∘ e.msg
local notation "W" => word x k v a e.msg e.noise e.mean

def original := e.law.map (W)

theorem measurable_word : Measurable (W) := by
  have hm : Measurable e.mean := (stronglyMeasurable_condExp.mono e.le).measurable
  exact measurable_pack (high_measurable x k v a e.msg e.noise e.msg_meas e.noise_meas)
    (hm.const_smul (√(v.g / (v.z-v.g^2*v.r))))

instance original_probability : IsProbabilityMeasure (original e k v a) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_word e k v a).aemeasurable).mpr inferInstance

theorem shared_lp : MemLp (X) 2 e.law := by
  rw [memLp_two_iff_integrable_sq_norm
    ((measurable_of_finite (axes x e.shared)).comp e.msg_meas).aestronglyMeasurable]
  change Integrable ((fun i => ‖axes x e.shared i‖^2) ∘ e.msg) e.law
  rw [← integrable_map_measure (measurable_of_finite _).aestronglyMeasurable
    e.msg_meas.aemeasurable]
  let : IsProbabilityMeasure (e.law.map e.msg) :=
    (Measure.isProbabilityMeasure_map_iff e.msg_meas.aemeasurable).mpr inferInstance
  exact Integrable.of_finite

theorem original_finite : Integrable (fun z => ‖z‖^2) (original e k v a) := by
  rw [original, integrable_map_measure (by fun_prop) (measurable_word e k v a).aemeasurable]
  simp only [Function.comp_def, word, norm_pack]
  have hm : MemLp e.mean 2 e.law := (shared_lp e).condExp (by norm_num)
  exact (high_energy x k v a e.msg e.noise e.msg_meas e.noise_meas e.joint).fun_add
    (hm.const_smul (√(v.g / (v.z-v.g^2*v.r)))).norm.integrable_sq

theorem high_measured (hh : b.highNoise ≤ 2) :
    e.G k v a ≤ highLoss (original e k v a) b :=
  high_degrade _ b (original_finite e k v a) hh

def error := ∫ ω, ‖(X) ω - e.mean ω‖^2 ∂e.law

theorem shared_energy :
    (∫ ω, ‖e.mean ω‖^2 ∂e.law) = (∑ i, axisPower x (e.shared i)) - error e := by
  have hm := congrArg Measure.fst e.joint
  rw [Measure.fst_map_prodMk e.msg_meas e.noise_meas,Measure.fst_prod] at hm
  unfold Experiment.mean
  rw [← projected_energy, conditional_energy e.le (shared_lp e)]
  rw [energy,blockLaw,← hm,Measure.map_map (measurable_of_finite _) e.msg_meas,
    integral_map ((measurable_of_finite _).comp e.msg_meas).aemeasurable (by fun_prop)]
  rfl

theorem pilot_energy (hp : 0 < PhasePrice.P0 v.g v.s+k.θ) :
    (∫ ω, ‖high x k v a e.msg e.noise ω‖^2 ∂e.law) =
      ((∑ i, axisPower x (a i)) + k.θ*Fintype.card ι)/(PhasePrice.P0 v.g v.s+k.θ) := by
  have h := high_measurable x k v a e.msg e.noise e.msg_meas e.noise_meas
  have ht := (heat_energy (integrable_block x a) 1 k.θ_nonneg).2
  rw [projected_energy, one_pow, one_mul, show Module.finrank ℝ (V ι) = Fintype.card ι
    by simp [V]] at ht
  rw [← integral_map (f := fun z => ‖z‖^2) h.aemeasurable (by fun_prop),
    high_law x k v a e.msg e.noise e.msg_meas e.noise_meas e.joint, pilot,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,sq_sqrt hp.le,integral_const_mul]
  rw [← ht,div_eq_inv_mul]
  rfl

end Six.MeanDegrade
