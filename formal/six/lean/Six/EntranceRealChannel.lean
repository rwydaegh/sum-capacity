import Six.EntranceRealRecover
import Six.RealFlowCompare

/-! Recover the shift and the moving signal from the observed label.
The shift is recorded in physical units, while score regression uses
the standardized observation. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Channel
  Comparison Comparison.TwoRows Finset Real RealFlow
open scoped RealInnerProductSpace

variable {ι κ κ' Ω W E : Type} [Fintype ι] [Fintype κ] [Fintype κ']
    [MeasurableSpace Ω] {n : ℕ} (a : Classes ι κ (Space n) Ω)
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W]
    (k : Constants) (v : Reference) (b : Heats) (u : ℝ)
    (row : κ' → Option Bool) (e : OrthonormalBasis κ' ℝ E)
    (μ : Measure W) [IsProbabilityMeasure μ] (S : κ' → ℝ) {X Q : W → E}

local notation "γ" => stdGaussian E
local notation "D" => (Ω × ι) × Space n

theorem channel (hx : MemLp X 2 μ) (hq : MemLp Q 2 μ)
    (axis : κ ↪ κ') (active : ∀ l, univ.filter (fun j => row j = some l) =
      (univ.filter (fun j => a.row j = l)).map axis)
    (point : W × E → D) (hp : HasLaw point a.draw (μ.prod γ))
    (I : Space n →L[ℝ] E)
    (hnoise : ∀ j, ∀ᵐ w ∂μ.prod γ, (√(S (axis j)))⁻¹ * ⟪e (axis j),w.2⟫ =
      (√(a.S k v b u j))⁻¹ * ⟪a.e j,(point w).2⟫)
    (hknown : Measurable[MeasurableSpace.comap (fun w => (point w).1.1) inferInstance]
      (fun w => Q w.1))
    (C : W × E → E)
    (hc : Measurable[MeasurableSpace.comap (fun w => (point w).1.1) inferInstance] C)
    (hs : ∀ i, 0 < S i)
    (hout : ∀ᵐ w ∂μ.prod γ, RealFlow.output e S X w =
      C w + I (a.residual k v b u (point w))) :
    ∃ (h : Placement a k v b u row e μ S X Q) (g : Ω → E),
      h.axis = axis ∧ h.point = point ∧ Measurable g ∧ Measurable h.q ∧
      (∀ᵐ w ∂μ.prod γ, RealFlow.output e S X w =
        g (h.point w).1.1 + I (a.residual k v b u (h.point w))) ∧
      (∀ᵐ w ∂μ.prod γ, g (h.point w).1.1 = C w) := by
  let L := inverseRoot e S
  have he : ∀ᵐ w ∂μ.prod γ, L (X w.1) + w.2 =
      (L ∘ C) w + (L.comp I) (a.residual k v b u (point w)) := by
    filter_upwards [hout] with w hw
    have hh := congrArg L hw
    unfold L at hh
    rw [RealFlow.output,map_add,map_add,inv_rootMap e S hs] at hh
    exact hh
  obtain ⟨h,ha,hp',hA,hm,hq'⟩ := a.placement_exists k v b u row e μ S hx hq axis active point hp
    (L.comp I) hnoise hknown (L ∘ C) (L.continuous.measurable.comp hc) he
  let g := rootMap e S ∘ h.c
  refine ⟨h,g,ha,hp',(rootMap e S).continuous.measurable.comp hm,hq',?_⟩
  have hg : ∀ᵐ w ∂μ.prod γ, RealFlow.output e S X w =
        g (h.point w).1.1 + I (a.residual k v b u (h.point w)) := by
    filter_upwards [h.output] with w hw
    have hh := congrArg (rootMap e S) hw
    rw [map_add,map_add,rootMap_inv e S hs,hA,ContinuousLinearMap.comp_apply] at hh
    unfold L at hh
    rw [rootMap_inv e S hs] at hh
    exact hh
  refine ⟨hg,?_⟩
  filter_upwards [hg,hout] with w hw hz
  rw [← hp'] at hz
  exact add_right_cancel (hw.symm.trans hz)

end Six.EntranceReal.Classes
