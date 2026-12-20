import Six.EntranceRealPlacement
import Six.EntranceRealDrawMoments

/-! Conditional moment and score identities on the full observation.
The same placement is used for every pairing, including the relative
Fisher information charged to the diagonal divergence. -/

noncomputable section
namespace Six.EntranceReal.Classes.Placement

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Channel
  Comparison Comparison.TwoRows Finset Real RealFlow
open scoped RealInnerProductSpace

variable {ι κ κ' Ω W E : Type} [Fintype ι] [Fintype κ] [Fintype κ']
    [MeasurableSpace Ω] {n : ℕ} {a : Classes ι κ (Space n) Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [MeasurableSpace W]
    {k : Constants} {v : Reference} {b : Heats} {u : ℝ}
    {row : κ' → Option Bool} {e : OrthonormalBasis κ' ℝ E}
    {μ : Measure W} {S : κ' → ℝ} {X Q : W → E}
    (h : Placement a k v b u row e μ S X Q)

local notation "γ" => stdGaussian E
local notation "D" => (Ω × ι) × Space n
local notation "T" => a.S k v b u

theorem centered (l : Bool) :
    (∑ j ∈ univ.filter (fun j => row j = some l),
      ∫ w, h.F.val j w * ⟪e j,Q w.1⟫ ∂μ.prod γ) = 0 := by
  rw [h.sum]
  refine sum_eq_zero fun j _ => ?_
  let q (z : Ω) := ⟪e (h.axis j),h.q z⟫
  have hi : MemLp q 2 a.μ := h.hq.continuousLinearMap_comp (innerSL ℝ (e (h.axis j)))
  have hh : MemLp (fun z : D => q z.1.1) 2 a.draw := a.label_law.memLp_comp hi
  refine Eq.trans ?_ (a.draw_center k v b u j q hi)
  refine Eq.trans ?_ (h.law.integral_comp
    ((a.coordinate_lp k v b u j).integrable_mul hh).aestronglyMeasurable)
  refine integral_congr_ae ?_
  filter_upwards [h.known] with w hw
  rw [h.F_val,hw]
  rfl

theorem response (hs : ∀ i, 0 < (T) i) (l : Bool) :
    (∑ j ∈ univ.filter (fun j => row j = some l),
      ∫ w, h.F.val j w * h.Z.val j w ∂μ.prod γ) = ((univ.filter (fun i => a.row i = l)).card : ℝ) := by
  rw [h.sum]
  have he (j) : (∫ w, h.F.val (h.axis j) w * h.Z.val (h.axis j) w ∂μ.prod γ) = 1 := by
    simp_rw [h.F_val,h.Z_val]
    refine Eq.trans ?_ (a.draw_response k v b u j hs)
    exact h.law.integral_comp
      ((a.coordinate_lp k v b u j).integrable_mul (a.Zaxis_lp k v b u j)).aestronglyMeasurable
  simp only [he,sum_const,nsmul_eq_mul,mul_one]

theorem second (hs : ∀ i, 0 < (T) i) (l : Bool) :
    (∑ j ∈ univ.filter (fun j => row j = some l),
      ∫ w, h.Z.val j w^2 ∂μ.prod γ) =
      a.inputPower l + ((univ.filter (fun i => a.row i = l)).card : ℝ) * variance k v b u l := by
  rw [h.sum,← a.row_second k v b u hs l]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [h.Z_val]
  exact h.law.integral_comp (a.Zaxis_lp k v b u j).integrable_sq.aestronglyMeasurable

theorem projected (l : Bool) :
    (∑ j ∈ univ.filter (fun j => row j = some l),
      ∫ w, (h.F.val j w - (target k v b u l)⁻¹ * h.Z.val j w)^2 ∂μ.prod γ) =
      a.score k v b u l := by
  rw [h.sum,← a.draw_relative k v b u l]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [h.F_val,h.Z_val]
  exact h.law.integral_comp ((a.coordinate_lp k v b u j).sub
    ((a.Zaxis_lp k v b u j).const_mul (target k v b u l)⁻¹)).integrable_sq.aestronglyMeasurable

end Six.EntranceReal.Classes.Placement
