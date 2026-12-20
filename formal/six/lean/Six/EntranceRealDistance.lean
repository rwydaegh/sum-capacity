import Six.EntranceRealTransport
import Six.EntranceRealEntropy

/-! Recover the individual block costs from the measurable transport.
Either block may be empty. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Channel
  Comparison Comparison.TwoRows Finset Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {n : ℕ} (a : Classes ι κ (Space n) Ω)
    (k : Constants) (v : Reference) (b : Heats)
    (m : Smoothing k b) {δ u : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)
    [MeasurableSpace ι] [MeasurableSingletonClass ι]

def blockDistance (l : Bool) (z : Space n × Space n) :=
  ∑ i ∈ univ.filter (fun i => a.row i = l), ⟪a.e i,z.1-z.2⟫^2

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem blockDistance_nonneg (l : Bool) (z : Space n × Space n) : 0 ≤ a.blockDistance l z :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
include hv hg m in
theorem distance_eq (hu : u ∈ Set.Icc b.ell 1) (z : Space n × Space n) :
    a.distance k v b u z = ∑ l, a.blockDistance l z / target k v b u l := by
  rw [distance, ← a.e.sum_sq_inner_right, ← sum_fiberwise univ a.row]
  refine sum_congr rfl fun l _ => ?_
  rw [blockDistance,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have h : a.reference k v b u i = target k v b u l := by
    unfold reference Q S
    rw [(mem_filter.mp hi).2,target_eq]
  rw [inverseRoot,FineRotation.diag_inner,h,mul_pow,inv_pow,
    sq_sqrt (target_pos k v b m hv hg hu l).le,div_eq_inv_mul]

def Plan.average (c : Plan a k v b u) (l : Bool) :=
  ∫ z, a.blockDistance l z.2 ∂a.μ ⊗ₘ c.K

include hv hg m in
theorem couple (hu : u ∈ Set.Icc b.ell 1) :
    ∃ c : Plan a k v b u, (∀ l, Integrable (fun z => a.blockDistance l z.2) (a.μ ⊗ₘ c.K)) ∧
      (∑ l, c.average a k v b l / target k v b u l) ≤ a.divergence k v b u := by
  obtain ⟨c,hi,he⟩ := a.transport k v b m hv hg hu
  have ht := target_pos k v b m hv hg hu
  have hh (l : Bool) : Integrable (fun z => a.blockDistance l z.2) (a.μ ⊗ₘ c.K) := by
    refine (hi.mul_const (target k v b u l)).mono' (by unfold blockDistance; fun_prop) ?_
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (a.blockDistance_nonneg l z.2),distance_eq a k v b m hv hg hu]
    exact (div_le_iff₀ (ht l)).mp (single_le_sum
      (f := fun t => a.blockDistance t z.2 / target k v b u t)
      (fun t _ => div_nonneg (a.blockDistance_nonneg _ _) (ht t).le) (mem_univ l))
  refine ⟨c,hh,?_⟩
  simp_rw [distance_eq a k v b m hv hg hu] at he
  rw [integral_finsetSum _ (fun l _ => (hh l).div_const _)] at he
  simp_rw [integral_div] at he
  exact he

end Six.EntranceReal.Classes
