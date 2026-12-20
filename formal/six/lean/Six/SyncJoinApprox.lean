import Six.SyncJoinConditional

/-! Continuity for all statistics needed after fixing the heats.
A single integrable bound on squared norms is preserved by fixed linear
maps, taking sums, and independent products. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Filter Real
open scoped Topology

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F]
    {x : Ω → E} {u : ℕ → Ω → E} {y : Ω → E} {v : ℕ → Ω → E}

structure Approx (μ : Measure Ω) (x : Ω → E) (u : ℕ → Ω → E) : Prop where
  meas : Measurable x
  finite_meas : ∀ l, Measurable (u l)
  point : ∀ ω, Tendsto (fun l => u l ω) atTop (𝓝 (x ω))
  bound : ∃ B, Integrable B μ ∧ ∀ l ω, ‖u l ω‖^2 ≤ B ω

namespace Approx

omit [SecondCountableTopology E] [SecondCountableTopology F] in
theorem linear (a : Approx μ x u) (f : E →L[ℝ] F) :
    Approx μ (f ∘ x) (fun l => f ∘ u l) := by
  obtain ⟨B,hB,h⟩ := a.bound
  refine ⟨f.continuous.measurable.comp a.meas, fun l => f.continuous.measurable.comp (a.finite_meas l),
    fun ω => f.continuous.continuousAt.tendsto.comp (a.point ω),
    _, hB.const_mul (‖f‖^2), fun l ω => ?_⟩
  refine (pow_le_pow_left₀ (norm_nonneg _) (f.le_opNorm _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (h l ω) (sq_nonneg _)

omit [NormedSpace ℝ E] in
theorem add (a : Approx μ x u) (b : Approx μ y v) :
    Approx μ (x+y) (fun l => u l+v l) := by
  obtain ⟨A,hA,h⟩ := a.bound
  obtain ⟨B,hB,k⟩ := b.bound
  refine ⟨a.meas.add b.meas, fun l => (a.finite_meas l).add (b.finite_meas l),
    fun ω => (a.point ω).add (b.point ω), _, (hA.add hB).const_mul 2, fun l ω => ?_⟩
  change ‖u l ω + v l ω‖^2 ≤ 2*(A ω + B ω)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [h l ω,k l ω,sq_nonneg (‖u l ω‖ - ‖v l ω‖)]

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem pull (a : Approx μ x u) {f : Ξ → Ω} (hf : MeasurePreserving f ν μ) :
    Approx ν (x ∘ f) (fun l => u l ∘ f) := by
  obtain ⟨A,hA,h⟩ := a.bound
  exact ⟨a.meas.comp hf.measurable, fun l => (a.finite_meas l).comp hf.measurable,
    fun z => a.point (f z), _, hf.integrable_comp_of_integrable hA, fun l z => h l (f z)⟩

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
theorem sq (a : Approx μ x u) :
    Tendsto (fun l => ∫ ω, ‖u l ω‖^2 ∂μ) atTop (𝓝 (∫ ω, ‖x ω‖^2 ∂μ)) := by
  obtain ⟨B,hB,h⟩ := a.bound
  refine tendsto_integral_of_dominated_convergence B
    (fun l => ((a.finite_meas l).norm.pow_const 2).aestronglyMeasurable) hB
    (fun l => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => (a.point ω).norm.pow 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h l ω

variable {n m : ℕ} {X : Ω → Space n} {U : ℕ → Ω → Space n}
  {Y : Ω → Space m} {V : ℕ → Ω → Space m}

theorem coord (a : Approx μ X U) (i : Fin n) :
    Tendsto (fun l => moment μ (U l) i) atTop (𝓝 (moment μ X i)) := by
  have ha := (a.linear (EuclideanSpace.proj i)).sq
  simp only [Real.norm_eq_abs, sq_abs] at ha
  exact ha

theorem joined (a : Approx μ X U) (b : Approx μ Y V) :
    Approx μ (join X Y) (fun l => join (U l) (V l)) := by
  obtain ⟨A,hA,h⟩ := a.bound
  obtain ⟨B,hB,k⟩ := b.bound
  refine ⟨join_meas a.meas b.meas, fun l => join_meas (a.finite_meas l) (b.finite_meas l),
    fun ω => (unstack n m).symm.continuous.continuousAt.tendsto.comp
      ((a.point ω).prodMk_nhds (b.point ω)), _, hA.add hB, fun l ω => ?_⟩
  rw [join, stack_sq]
  exact add_le_add (h l ω) (k l ω)

theorem scaled (a : Approx μ X U) (S : Fin n → ℝ) :
    Approx μ (units S X) (fun l => units S (U l)) :=
  a.linear (HeatBlocks.inverseRoot (axes n) S)

variable [IsProbabilityMeasure μ]

theorem entropy (a : Approx μ X U) :
    Tendsto (fun l => H μ (U l)) atTop (𝓝 (H μ X)) := by
  obtain ⟨B,hB,h⟩ := a.bound
  exact ((Smoothed.tendsto_entropy a.meas a.finite_meas hB h a.point).const_mul 2).sub_const _

omit [IsProbabilityMeasure μ] in
theorem cost (a : Approx μ X U) (P S : Fin n → ℝ) :
    Tendsto (fun l => ∑ i, reference (P i) (S i) (moment μ (U l) i)) atTop
      (𝓝 (∑ i, reference (P i) (S i) (moment μ X i))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((a.coord i).sub_const (P i)).div_const (P i + S i)).const_add _

theorem entry (a : Approx μ X U) (b : Approx μ Y V)
    (P S : Fin n → ℝ) (T : Fin m → ℝ) :
    Tendsto (fun l => heatedPsi μ (U l) (V l) P S T) atTop (𝓝 (heatedPsi μ X Y P S T)) :=
  ((((a.scaled S).joined (b.scaled T)).entropy).add_const _).sub (a.cost P S)

theorem exit (a : Approx μ X U) (b : Approx μ Y V)
    (P S : Fin n → ℝ) (w : ℝ) :
    Tendsto (fun l => exitValue μ (U l) (V l) P S w) atTop (𝓝 (exitValue μ X Y P S w)) :=
  (((a.scaled S).joined (b.scaled (fun _ => w))).entropy).sub (a.cost P S)

end Approx
end Six.SyncJoin
