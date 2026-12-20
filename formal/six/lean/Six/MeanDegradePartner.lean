import Six.MeanDegradePerm
import Six.MeanDegradeMarginal
import Six.WeakMinimum

/-! Put the two Gaussian partners in pilot order. The order used to
measure the weak and low displacements can differ from the order used
in the two pilot blocks. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real SyncJoin HeatBlocks
  CostLow Comparison TerminalRows
open scoped ENNReal

variable {a l p c h r : ℕ} (e : Fin a ⊕ Fin l ≃ Fin p)
    (A : Space c ≃ₗᵢ[ℝ] Space a) (L : Space h ≃ₗᵢ[ℝ] Space l) (g : ℝ)

def arrange : Space c × Space h →L[ℝ] Space p :=
  let u := A.toContinuousLinearEquiv.toContinuousLinearMap.prodMap
    L.toContinuousLinearEquiv.toContinuousLinearMap
  let v := (perm e).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (unstack a l).symm.toContinuousLinearMap
  √g • (v.comp u)

theorem arrange_apply (x : Space c) (y : Space h) :
    arrange e A L g (x,y) = (perm e).symm (stack (√g • A x) (√g • L y)) := by
  change √g • (perm e).symm (stack (A x) (L y)) = _
  rw [← map_smul]
  exact congrArg (perm e).symm (map_smul (unstack a l).symm (√g) (A x,L y)).symm

theorem arrange_split (x : Space c) (y : Space h) :
    split e (arrange e A L g (x,y)) = (√g • A x,√g • L y) := by
  rw [arrange_apply]
  change (unstack a l) (perm e ((perm e).symm ((unstack a l).symm (_, _)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem arrange_sq (hg : 0 ≤ g) (x : Space c) (y : Space h) :
    ‖arrange e A L g (x,y)‖^2 = g*(‖x‖^2+‖y‖^2) := by
  rw [arrange_apply,LinearIsometryEquiv.norm_map,stack_sq,norm_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow,mul_pow,sq_sqrt hg,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,mul_add]

theorem arrange_normal {v t : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v) (ht : 0 ≤ t) (q : Fin p → ℝ)
    (hq : MeasurePreserving (split e) (gaussian (axes p) q)
      ((normal a (g*v)).prod (normal l (g*t)))) :
    MeasurePreserving (arrange e A L g) ((normal c v).prod (normal h t))
      (gaussian (axes p) q) := by
  have ha := (GaussianInputs.scale (√g) hv).comp (normal_map A v)
  have hl := (GaussianInputs.scale (√g) ht).comp (normal_map L t)
  rw [sq_sqrt hg] at ha hl
  have he : ⇑(arrange e A L g) = (split e).symm ∘ Prod.map
      ((fun z => √g • z) ∘ A) ((fun z => √g • z) ∘ L) := by
    funext z
    exact (split e).eq_symm_apply.mpr (arrange_split e A L g z.1 z.2)
  rw [he]
  exact (hq.symm (split e)).comp (ha.prod hl)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Space c × Space r} {U : Ω → Space h} {v t E : ℝ}
    (J : Joined μ X U v t E)

def partner (ω : Sample Ω h c) := arrange e A L g (ω.2,ω.1.2)

def diff (X : Ω → Space c × Space r) (U : Ω → Space h) (ω : Sample Ω h c) :=
  arrange e A L g ((X ω.1.1).1-ω.2,U ω.1.1-ω.1.2)

def warm (X : Ω → Space c × Space r) (ω : Sample Ω h c) := (X ω.1.1).2

omit [MeasurableSpace Ω] in
theorem diff_partner (ω : Sample Ω h c) :
    diff e A L g X U ω + partner e A L g ω = arrange e A L g ((X ω.1.1).1,U ω.1.1) := by
  rw [diff,partner,← map_add]
  simp only [Prod.mk_add_mk,sub_add_cancel]

theorem partner_meas : Measurable (partner (Ω := Ω) e A L g) :=
  (arrange e A L g).continuous.measurable.comp (measurable_snd.prodMk measurable_fst.snd)

theorem diff_meas (hx : Measurable X) (hu : Measurable U) :
    Measurable (diff e A L g X U) :=
  (arrange e A L g).continuous.measurable.comp
    (((hx.fst.comp measurable_fst.fst).sub measurable_snd).prodMk
      ((hu.comp measurable_fst.fst).sub measurable_fst.snd))

theorem partner_independent (hx : Measurable X) (hg : 0 ≤ g) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (q : Fin p → ℝ) (hq : MeasurePreserving (split e) (gaussian (axes p) q)
      ((normal a (g*v)).prod (normal l (g*t)))) (s : ℝ) :
    J.law.map (fun ω => (s • warm X ω,partner e A L g ω)) =
      (J.law.map (fun ω => s • warm X ω)).prod (gaussian (axes p) q) := by
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have hs := (measurePreserving_prodAssoc _ _ _).comp J.product
  have hd := ((measurable_id.const_smul s).measurePreserving (μ.map X).snd).prod
    (arrange_normal e A L g hg hv ht q hq)
  have hh := hd.comp hs
  have he : J.law.map (fun ω => s • warm X ω) = (μ.map X).snd.map (fun z => s • z) :=
    ((measurable_id.const_smul s).measurePreserving (μ.map X).snd |>.comp
      (measurePreserving_fst.comp hs)).map_eq
  rw [he]
  exact hh.map_eq

omit [IsProbabilityMeasure μ] in
theorem diff_sq (hg : 0 ≤ g) :
    (∫ ω, ‖diff e A L g X U ω‖^2 ∂J.law) =
      g * ∫ ω, ‖(X ω.1.1).1-ω.2‖^2 + ‖U ω.1.1-ω.1.2‖^2 ∂J.law := by
  simp only [diff,arrange_sq e A L g hg,integral_const_mul]

theorem diff_cost {k : Constants} {u : Reference} {f : Frame} {i z : Row}
    (j : Joined μ X U v (1+u.p) (allowance u k f z i))
    (hx : Measurable X) (hg : 0 ≤ u.g)
    (ht : z.T = WeakNoise.minimum (μ.map X) v)
    (he : z.EL = u.g*(1+u.p)*allowance u k f z i) :
    (∫ ω, ‖diff e A L u.g X U ω‖^2 ∂j.law) ≤ u.g*z.T+z.EL := by
  rw [diff_sq e A L u.g j hg]
  exact (WeakNoise.joint j hx hg ht he).2.2

end Six.MeanDegrade
