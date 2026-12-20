import Six.RealFlowAxes
import Six.RealFlowPath

/-! Joint variation of the signal and the diagonal Gaussian variance.
We differentiate in standard coordinates and undo the change of scale
in each term. The input need only have finite second moment. -/

noncomputable section
namespace Six.EntranceReal.RealFlow

open MeasureTheory ProbabilityTheory Finset Real Mixture FineRotation
open HeatBlocks (inverseRoot)
open scoped RealInnerProductSpace

variable {E Ω W κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [Fintype κ] (e : OrthonormalBasis κ ℝ E)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X V : Ω → E}

local notation "γ" => stdGaussian E

theorem pairing_add (hm : Measurable X) {Y Z : Ω → E}
    (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ) :
    pairing μ X (fun w => Y w + Z w) = pairing μ X Y + pairing μ X Z := by
  unfold pairing
  simp only [inner_add_right]
  exact integral_add (Heat.pair_int (score_lp μ X hm) (hy.comp_fst γ))
    (Heat.pair_int (score_lp μ X hm) (hz.comp_fst γ))

theorem pairing_diag (hm : Measurable X) (hi : MemLp V 2 μ) (a : κ → ℝ) :
    pairing μ X (diag e a ∘ V) =
      ∑ j, a j * ∫ w, axis e μ X j w * ⟪e j, V w.1⟫ ∂μ.prod γ := by
  have hd (y : E) : diag e a y = ∑ j, a j • proj e j y := by
    simp only [FineRotation.diag, _root_.sum_apply, _root_.smul_apply, proj]
  have he (w : Ω × E) :
      ⟪score (μ.map X) (X w.1+w.2), (diag e a ∘ V) w.1⟫ =
        ∑ j, a j * (axis e μ X j w * ⟪e j, V w.1⟫) := by
    rw [Function.comp_apply,hd,inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right,proj_eq,real_inner_smul_right,
      real_inner_comm (e j) (score _ _),mul_comm ⟪e j, V w.1⟫]
    rfl
  have hh (j : κ) : MemLp (fun w : Ω × E => ⟪e j, V w.1⟫) 2 (μ.prod γ) :=
    (hi.comp_fst γ).continuousLinearMap_comp (innerSL ℝ (e j))
  have hI (j : κ) : Integrable (fun w => a j * (axis e μ X j w * ⟪e j, V w.1⟫))
      (μ.prod γ) := ((axis_lp e μ hm j).integrable_mul (hh j)).const_mul (a j)
  unfold pairing
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hI j)]
  simp only [integral_const_mul]

theorem pairing_coordinates (hm : Measurable X) (hi : MemLp V 2 μ) (S : κ → ℝ) :
    pairing μ (inverseRoot e S ∘ X) (inverseRoot e S ∘ V) =
      ∑ j, ∫ w, component e μ X S j w * ⟪e j, V w.1⟫ ∂μ.prod γ := by
  rw [show inverseRoot e S ∘ V = diag e (fun j => (√(S j))⁻¹) ∘ V from rfl,
    pairing_diag e μ ((inverseRoot e S).continuous.measurable.comp hm) hi]
  simp only [component,axis,Function.comp_apply,mul_assoc,integral_const_mul]

variable {u : ℝ} {β S : ℝ → κ → ℝ} {a d : κ → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem diag_derivative (hb : ∀ j, HasDerivAt (fun v => β v j) (a j) u) :
    HasDerivAt (fun t => diag e (β t)) (diag e a) u := by
  unfold FineRotation.diag
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h := (hb j).smul_const (InnerProductSpace.rankOne ℝ (e j) (e j))
  exact h

private theorem invSqrt_derivative {s : ℝ → ℝ} {c : ℝ}
    (hd : HasDerivAt s c u) (hs : 0 < s u) :
    HasDerivAt (fun v => (√(s v))⁻¹) (-c / (2*s u) * (√(s u))⁻¹) u := by
  have hr := sqrt_pos.mpr hs
  have hu := (hasDerivAt_inv hr.ne').comp u ((Real.hasDerivAt_sqrt hs.ne').comp u hd)
  refine hu.congr_deriv ?_
  field_simp
  rw [sq_sqrt hs.le]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inverseRoot_derivative (hd : ∀ j, HasDerivAt (fun v => S v j) (d j) u)
    (hs : ∀ j, 0 < S u j) :
    HasDerivAt (fun t => inverseRoot e (S t))
      ((diag e (fun j => -d j / (2*S u j))).comp (inverseRoot e (S u))) u := by
  refine (diag_derivative e (β := fun t j => (√(S t j))⁻¹)
    (a := fun j => -d j / (2*S u j) * (√(S u j))⁻¹)
    (fun j => invSqrt_derivative (hd j) (hs j))).congr_deriv ?_
  apply ContinuousLinearMap.ext
  intro x
  apply e.repr.injective
  ext j
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    ContinuousLinearMap.comp_apply,inverseRoot,diag_inner,diag_inner,diag_inner,mul_assoc]

private theorem rescale {s : ℝ} (hs : 0 < s) (d f q : ℝ) :
    2 * (-d / (2*s) * (1-f)) + d/s + 2*q = d * (s⁻¹ * f) + 2*q := by
  field_simp
  ring

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- Joint center and heat derivative in physical coordinates. The
observing map and the diagonal variance can vary independently. -/
theorem H_path {U : Ω → W} (hm : Measurable U) (hi : MemLp U 2 μ)
    {A : ℝ → W →L[ℝ] E} {D : W →L[ℝ] E} (ha : HasDerivAt A D u)
    (hd : ∀ j, HasDerivAt (fun v => S v j) (d j) u) (hs : ∀ j, 0 < S u j) :
    HasDerivAt (fun t => H e μ (A t ∘ U) (S t))
      (∑ j, (d j * (∫ w, component e μ (A u ∘ U) (S u) j w ^ 2 ∂μ.prod γ) +
        2 * ∫ w, component e μ (A u ∘ U) (S u) j w * ⟪e j, D (U w.1)⟫ ∂μ.prod γ)) u := by
  let R := inverseRoot e (S u)
  let X := A u ∘ U
  let V := D ∘ U
  let a (j : κ) := -d j / (2*S u j)
  have hx : Measurable X := (A u).continuous.measurable.comp hm
  have hy : Measurable (R ∘ X) := R.continuous.measurable.comp hx
  have hX : MemLp (R ∘ X) 2 μ := (hi.continuousLinearMap_comp (A u)).continuousLinearMap_comp R
  have hv : MemLp V 2 μ := hi.continuousLinearMap_comp D
  have hc := (inverseRoot_derivative e hd hs).clm_comp ha
  have hl : HasDerivAt (fun v => ∑ j, log (S v j)) (∑ j, d j / S u j) u :=
    HasDerivAt.fun_sum fun j _ => (hd j).log (hs j).ne'
  refine (((entropy_path μ hm hi hc).const_mul 2).add hl).congr_deriv ?_
  change 2 * pairing μ (R ∘ X) (fun w => (diag e a ∘ (R ∘ X)) w + (R ∘ V) w) + _ = _
  have h₁ : MemLp (diag e a ∘ (R ∘ X)) 2 μ := hX.continuousLinearMap_comp (diag e a)
  have h₂ : MemLp (R ∘ V) 2 μ := hv.continuousLinearMap_comp R
  rw [pairing_add μ hy h₁ h₂,
    pairing_diag e μ hy hX, pairing_coordinates e μ hx hv, mul_add, add_right_comm, mul_sum,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [axis_center e μ hy hX j,component_sq e μ X (S u) j (hs j)]
  exact rescale (hs j) (d j) (∫ w, axis e μ (R ∘ X) j w ^ 2 ∂μ.prod γ)
    (∫ w, component e μ X (S u) j w * ⟪e j, V w.1⟫ ∂μ.prod γ)

/-- The measured letter consists of a fixed term and a second signal
whose amplitude varies separately along each axis. -/
theorem H_path_coordinates {Q : Ω → E}
    (hX : Measurable X) (hi : MemLp X 2 μ) (hQ : Measurable Q) (hj : MemLp Q 2 μ)
    (hb : ∀ j, HasDerivAt (fun v => β v j) (a j) u)
    (hd : ∀ j, HasDerivAt (fun v => S v j) (d j) u) (hs : ∀ j, 0 < S u j) :
    HasDerivAt (fun t => H e μ (fun w => X w + diag e (β t) (Q w)) (S t))
      (∑ j, (d j * (∫ w, component e μ (fun z => X z + diag e (β u) (Q z))
        (S u) j w ^ 2 ∂μ.prod γ) +
        2 * a j * (∫ w, component e μ (fun z => X z + diag e (β u) (Q z))
          (S u) j w * ⟪e j, Q w.1⟫ ∂μ.prod γ))) u := by
  let U (w : Ω) := (X w,Q w)
  let P := ContinuousLinearMap.fst ℝ E E
  let R := ContinuousLinearMap.snd ℝ E E
  have hU : MemLp U 2 μ := by
    have hu := (hi.continuousLinearMap_comp (ContinuousLinearMap.inl ℝ E E)).add
      (hj.continuousLinearMap_comp (ContinuousLinearMap.inr ℝ E E))
    simpa only [Pi.add_def,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk,add_zero,zero_add,U] using hu
  have ha : HasDerivAt (fun t => P + (diag e (β t)).comp R) ((diag e a).comp R) u := by
    have hR : HasDerivAt (fun t => (diag e (β t)).comp R) ((diag e a).comp R) u := by
      refine ((diag_derivative e hb).clm_comp (hasDerivAt_const u R)).congr_deriv ?_
      rw [ContinuousLinearMap.comp_zero,add_zero]
    refine (hasDerivAt_const_add_iff (f := fun t => (diag e (β t)).comp R)
      (x := u) (f' := (diag e a).comp R) P).mpr ?_
    exact hR
  refine (H_path e μ (hX.prodMk hQ) hU ha hd hs).congr_deriv ?_
  refine sum_congr rfl fun j _ => ?_
  change _ + 2 * (∫ w, component e μ (fun z => X z + diag e (β u) (Q z))
    (S u) j w * ⟪e j, diag e a (Q w.1)⟫ ∂μ.prod γ) = _
  simp_rw [diag_inner,mul_left_comm _ (a j),integral_const_mul,← mul_assoc]
  rfl

end Six.EntranceReal.RealFlow
