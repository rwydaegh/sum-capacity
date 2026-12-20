import Six.EntranceRealPlacement
import Six.EntranceRealDrawMoments
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! A conditional draw determines an actual placement once both the
moving signal and the offset left over after removing the residual are
measurable with respect to the observed label. The integrability of
both factors follows from the original Gaussian experiment. -/

noncomputable section
namespace Six.EntranceReal

open MeasureTheory ProbabilityTheory HeatBlocks Letters Letters.Channel
  Comparison Comparison.TwoRows Finset Real RealFlow
open scoped RealInnerProductSpace

section

variable {Ω W E : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure W} {ν : Measure Ω}
    {L : W → Ω} {Y : W → E}

theorem recover (hl : HasLaw L ν μ) (hi : MemLp Y 2 μ)
    (h : ∃ F : W → E, Measurable[MeasurableSpace.comap L inferInstance] F ∧ Y =ᵐ[μ] F) :
    ∃ c : Ω → E, Measurable c ∧ MemLp c 2 ν ∧ ∀ᵐ w ∂μ, Y w = c (L w) := by
  obtain ⟨F,hF,he⟩ := h
  obtain ⟨c,hc,rfl⟩ := hF.exists_eq_measurable_comp
  refine ⟨c,hc,?_,he⟩
  have hh : MemLp (c ∘ L) 2 μ := MemLp.ae_eq he hi
  rw [← hl.map_eq,memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable,
    integrable_map_measure (hc.norm.pow_const 2).aestronglyMeasurable hl.aemeasurable]
  exact hh.norm.integrable_sq

end

namespace Classes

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

theorem placement_exists (hx : MemLp X 2 μ) (hq : MemLp Q 2 μ)
    (axis : κ ↪ κ') (active : ∀ l, univ.filter (fun j => row j = some l) =
      (univ.filter (fun j => a.row j = l)).map axis)
    (point : W × E → D) (hp : HasLaw point a.draw (μ.prod γ))
    (A : Space n →L[ℝ] E)
    (hnoise : ∀ j, ∀ᵐ w ∂μ.prod γ, (√(S (axis j)))⁻¹ * ⟪e (axis j),w.2⟫ =
      (√(a.S k v b u j))⁻¹ * ⟪a.e j,(point w).2⟫)
    (hknown : Measurable[MeasurableSpace.comap (fun w => (point w).1.1) inferInstance]
      (fun w => Q w.1))
    (C : W × E → E)
    (hc : Measurable[MeasurableSpace.comap (fun w => (point w).1.1) inferInstance] C)
    (hout : ∀ᵐ w ∂μ.prod γ, inverseRoot e S (X w.1) + w.2 =
      C w + A (a.residual k v b u (point w))) :
    ∃ h : Placement a k v b u row e μ S X Q, h.axis = axis ∧ h.point = point ∧ h.A = A ∧
      Measurable h.c ∧ Measurable h.q := by
  have hl : HasLaw (fun w => (point w).1.1) a.μ (μ.prod γ) := a.label_law.fun_comp hp
  have hy : MemLp (fun w : W × E => Q w.1) 2 (μ.prod γ) := hq.comp_fst _
  obtain ⟨q,mq,hq',he⟩ := recover hl hy ⟨_,hknown,Filter.EventuallyEq.rfl⟩
  let Y (w : W × E) := inverseRoot e S (X w.1) + w.2 - A (a.residual k v b u (point w))
  have hi : MemLp Y 2 (μ.prod γ) :=
    (((hx.comp_fst _).continuousLinearMap_comp (inverseRoot e S)).add
      ((IsGaussian.memLp_two_id (μ := γ)).comp_snd _)).sub
        ((hp.memLp_comp (a.residual_lp k v b u)).continuousLinearMap_comp A)
  have hf : Y =ᵐ[μ.prod γ] C := hout.mono fun _ hw => sub_eq_iff_eq_add.mpr hw
  obtain ⟨c,mc,hc',he'⟩ := recover hl hi ⟨C,hc,hf⟩
  refine ⟨⟨axis,active,point,hp,c,hc',q,hq',A,?_,hnoise,he⟩,rfl,rfl,rfl,mc,mq⟩
  exact he'.mono fun _ hw => sub_eq_iff_eq_add.mp hw

end Classes
end Six.EntranceReal
