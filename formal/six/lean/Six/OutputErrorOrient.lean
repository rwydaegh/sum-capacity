import Six.OutputErrorAxis
import Six.OutputErrorData
import Six.OutputSecondSample

/-! # The two reading errors before adding the high noises

Independence is needed only for the two original senders. The two
fresh high-coordinate noises can be attached after the words and
their auxiliary data have been sampled.
-/

noncomputable section
namespace Six.OutputError.Reading

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real
  Comparison Frames PhasePrice FineRotation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (e : OrthonormalBasis ι ℝ E) (c : ι → ℝ)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {Y O N R : Ω → E}

local notation "γ" => stdGaussian E
local notation "D" => (Ω × E) × E
local notation "μ" => Measure.prod (ρ.prod γ) γ

theorem independent (τ d q p : ℝ) (hy : Measurable Y) (ho : Measurable O)
    (hn : Measurable N) (hr : Measurable R)
    (hi : IndepFun (fun z => (Y z,O z,N z)) R ρ) :
    IndepFun (linearField e c q p (clean τ Y) (fun z => O z.1.1) (fun z => N z.1.1)
      (high τ d Y)) (fun z => R z.1.1) μ := by
  let F (z : Ω) := (Y z,O z,N z)
  have hm : Measurable F := hy.prodMk (ho.prodMk hn)
  have hu := OutputSecond.extend_indep ρ γ hm hr hi
  have hh := OutputSecond.extend_indep (ρ.prod γ) γ
    ((hm.comp measurable_fst).prodMk measurable_snd) (hr.comp measurable_fst) hu
  let G (z : ((E × E × E) × E) × E) :=
    let x := z.1.1.1 + √τ • z.1.2
    diag e (fun i => (q+p)/(c i)^2) (diag e c x + z.1.1.2.1 - z.1.1.2.2) -
      p • diag e (fun i => (c i)⁻¹) (x + √d • z.2)
  have hg : Measurable G := by unfold G; fun_prop
  exact hh.comp hg measurable_id

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P Q)
    (w : ℝ) (r : Bool)
    (b : OrthonormalBasis (active a w r) ℝ E) {j : Row} {f : Frame}

local notation "s₀" => sine a w r

omit [IsProbabilityMeasure ρ] in
theorem difference {B m Z G : Ω → E} {t : ℝ}
    (hb : MemLp B 2 ρ) (hm : MemLp m 2 ρ)
    (ho : MemLp O 2 ρ) (hn : MemLp N 2 ρ)
    (hx : ∀ z, O z = diag b s₀ (B z + Z z)) (hy : ∀ z, N z = diag b s₀ (m z + √t • G z))
    (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hG : MeasurePreserving G ρ (stdGaussian E))
    (hZ : MeasurePreserving Z ρ (stdGaussian E)) (hB : f.B = Frames.B a w)
    (hR : (∫ z, ‖B z-m z‖^2 ∂ρ) ≤ j.eB) :
    (∫ z, ‖N z-O z‖^2 ∂ρ) ≤ (3*(√f.B+√j.eB))^2 := by
  have hz : MemLp Z 2 ρ := IsGaussian.memLp_two_id.comp_measurePreserving hZ
  have hg : MemLp G 2 ρ := IsGaussian.memLp_two_id.comp_measurePreserving hG
  have hh := reading_difference a w r b hb hm hz (hg.const_smul (√t)) ho hn hx hy
    ht ht' hG (fun _ => rfl) hZ hB hR
  have he := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [← coord_sub b hn ho,coord_energy] at he
  exact he

omit [IsProbabilityMeasure ρ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem residual_energy {a g : ℝ} (ha : a^2 = g) (R : Ω → E) :
    (∫ z, ‖a⁻¹ • R z‖^2 ∂ρ) = (∫ z, ‖R z‖^2 ∂ρ)/g := by
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,ha,integral_const_mul,
    div_eq_inv_mul]

end Six.OutputError.Reading
