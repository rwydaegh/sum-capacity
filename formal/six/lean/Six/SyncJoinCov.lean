import Six.SyncJoinLimits

/-! The two displacement statistics commute with the finite
approximation. The high coordinates are untouched by the label. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync Filter
open scoped Topology RealInnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ}

omit [IsProbabilityMeasure μ] in
theorem Approx.product {X Y : Ω → ℝ} {U V : ℕ → Ω → ℝ}
    (a : Approx μ X U) (b : Approx μ Y V) :
    Tendsto (fun l => ∫ ω, U l ω * V l ω ∂μ) atTop (𝓝 (∫ ω, X ω * Y ω ∂μ)) := by
  obtain ⟨A,hA,h⟩ := a.bound
  obtain ⟨B,hB,k⟩ := b.bound
  refine tendsto_integral_of_dominated_convergence (fun ω => A ω + B ω)
    (fun l => ((a.finite_meas l).mul (b.finite_meas l)).aestronglyMeasurable)
    (hA.add hB) (fun l => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => (a.point ω).mul (b.point ω))
  rw [norm_mul]
  nlinarith only [h l ω, k l ω, sq_nonneg (‖U l ω‖ - ‖V l ω‖), sq_nonneg ‖U l ω‖,
    sq_nonneg ‖V l ω‖]

namespace Setup

variable (s : Setup n m)

def offset : Space (n+m) →L[ℝ] Space (n+m) :=
  FineRotation.diag (axes (n+m)) (fun i => SyncLabel.scale (s.L i))

theorem offset_coord (z : Space (n+m)) (i : Fin (n+m)) :
    s.offset z i = SyncLabel.scale (s.L i) * z i := by
  simpa only [offset, axes, EuclideanSpace.basisFun_inner] using
    FineRotation.diag_inner (axes (n+m)) (fun j => SyncLabel.scale (s.L j)) i z

theorem offset_stack (z : Space (n+m)) :
    s.offset z = stack (HeatBlocks.rootMap (axes n) s.a (fstMap n m z)) (0 : Space m) := by
  apply stack_ext
  · intro i
    rw [offset_coord, stack_left, root_apply, L, cat_left, SyncLabel.scale]
    rfl
  · intro i
    rw [offset_coord, stack_right, L, cat_right, SyncLabel.scale, zero_mul]
    rfl

theorem offset_word (Z : Word (n+m)) (i : Z.I) :
    s.offset (Z.X i) = SyncLabel.displacement s.L Z i := by
  ext j
  exact s.offset_coord _ _

def power (μ : Measure Ω) (Z : Ω → Space (n+m)) :=
  ∫ ω, ‖s.offset (Z ω)‖^2 ∂μ

def cov (μ : Measure Ω) (Z : Ω → Space (n+m)) :=
  ∑ i, ∑ j : Fin m, (∫ ω, s.offset (Z ω) i * Z ω (Fin.natAdd n j) ∂μ)^2

def wordCov (Z : Word (n+m)) :=
  SyncComplement.cross (axes m) Z.p (right (n := n) (m := m) Z)
    (fun i a => SyncLabel.displacement s.L Z a i)

omit [IsProbabilityMeasure μ] in
theorem sample_power (z : Sample μ (n+m)) :
    s.power μ z.draw = SyncLabel.power s.L z.word := by
  have he := z.law.hasLaw.integral_comp
    (measurable_of_finite (fun a => ‖s.offset (z.word.X a)‖^2)).aestronglyMeasurable
  rw [Entropy.Law.integral_dist] at he
  rw [SyncLabel.power_eq]
  refine he.trans ?_
  simp only [offset_word, smul_eq_mul]

omit [IsProbabilityMeasure μ] in
theorem sample_cov (z : Sample μ (n+m)) : s.cov μ z.draw = s.wordCov z.word := by
  unfold cov wordCov SyncComplement.cross
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he := z.law.hasLaw.integral_comp (measurable_of_finite
    (fun a => s.offset (z.word.X a) i * z.word.X a (Fin.natAdd n j))).aestronglyMeasurable
  rw [Entropy.Law.integral_dist] at he
  refine congrArg (· ^ 2) (he.trans ?_)
  simp only [offset_word, smul_eq_mul, axes, EuclideanSpace.basisFun_inner]
  rfl

variable {Z : Ω → Space (n+m)} {V : ℕ → Sample μ (n+m)}

omit [IsProbabilityMeasure μ] in
theorem finite_power (hz : Approx μ Z (fun l => (V l).draw)) :
    Tendsto (fun l => SyncLabel.power s.L (V l).word) atTop (𝓝 (s.power μ Z)) := by
  simp_rw [← sample_power s]
  exact (hz.linear s.offset).sq

omit [IsProbabilityMeasure μ] in
theorem finite_cov (hz : Approx μ Z (fun l => (V l).draw)) :
    Tendsto (fun l => s.wordCov (V l).word) atTop (𝓝 (s.cov μ Z)) := by
  simp_rw [← sample_cov s]
  unfold cov
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (((hz.linear s.offset).linear (EuclideanSpace.proj i)).product
    (hz.linear (EuclideanSpace.proj (Fin.natAdd n j)))).pow 2

end Setup
end Six.SyncJoin
