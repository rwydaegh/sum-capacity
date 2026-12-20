import Six.RealFlowInput

/-! Initial center and moving part of the actual observation. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Comparison Comparison.TwoRows Finset
open scoped RealInnerProductSpace

variable {κ Ω Ω' E : Type} [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {ρ : Measure Ω'}
    (row : κ → Option Bool) (e : OrthonormalBasis κ ℝ E)
    (k : Constants) (v : Reference) (b : Heats)
    (base mobile : Ω → E) (hb : Measurable base) (hi : MemLp base 2 μ)
    (hm : Measurable mobile) (hj : MemLp mobile 2 μ)

def actual : Input E μ where
  X := fun w => base w - mobile w
  Q := mobile
  mx := hb.sub hm
  mq := hm
  ix := hi.sub hj
  iq := hj

theorem actual_centers_one :
    (actual base mobile hb hi hm hj).centers row e k v b (fun _ => 1) 1 = base := by
  have he : extend row (fun _ => 1) (amp k v b 1) = fun _ => 1 := by
    funext j
    cases h : row j <;> simp [extend,h,amp,EulerPath.beta]
  funext w
  simp only [Input.centers,signal,he,FineRotation.diag_const,one_smul,actual,sub_add_cancel]

theorem actual_centers (u : ℝ) (w : Ω) :
    (actual base mobile hb hi hm hj).centers row e k v b (fun _ => 1) u w =
      base w + (FineRotation.diag e (extend row (fun _ => 1) (amp k v b u)) (mobile w) -
        mobile w) := by
  simp only [Input.centers,signal,actual]
  abel

def activePart : E →L[ℝ] E :=
  FineRotation.diag e (extend row 0 (fun _ => 1))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem active_inner (j : κ) (l : Bool) (hj : row j = some l) (y : E) :
    ⟪e j,activePart row e y⟫ = ⟪e j,y⟫ := by
  simp only [activePart,FineRotation.diag_inner,extend,hj,one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kept_inner (j : κ) (hj : row j = none) (y : E) :
    ⟪e j,activePart row e y⟫ = 0 := by
  simp only [activePart,FineRotation.diag_inner,extend,hj,Pi.zero_apply,zero_mul]

omit [FiniteDimensional ℝ E] in
theorem Input.power_of_law {x : Input E μ} {y : Input E ρ} (f : Frame) (j : Row)
    (hq : μ.map x.Q = ρ.map (activePart row e ∘ y.Q)) (hy : y.Power row e k v f j) :
    x.Power row e k v f j := by
  intro l
  refine Eq.trans ?_ (hy l)
  refine sum_congr rfl fun r hr => ?_
  have h : Measurable (fun z : E => ⟪e r,z⟫^2) :=
    ((innerSL ℝ (e r)).continuous.pow 2).measurable
  have hx := integral_map (μ := μ) x.mq.aemeasurable h.aestronglyMeasurable
  have hy' := integral_map (μ := ρ) ((activePart row e).continuous.measurable.comp y.mq).aemeasurable
    h.aestronglyMeasurable
  rw [hq] at hx
  refine (hx.symm.trans hy').trans ?_
  simp only [Function.comp_apply,active_inner row e r l (mem_filter.mp hr).2]

end Six.EntranceReal.RealFlow
