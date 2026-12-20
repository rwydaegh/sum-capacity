import Six.FineRotation
import Letters.Heated

/-! A standard Gaussian innovation independent of the retained noises.
First rotate the two fresh increments into the direction of their combined
precision and its orthogonal complement. A second rotation in each paired
coordinate separates the innovation from both readings at once. -/

noncomputable section
namespace Six.Innovation
open MeasureTheory ProbabilityTheory Finset Real FineRotation
open scoped RealInnerProductSpace

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (c s : κ → ℝ) {θ d : ℝ}

def precision (θ d : ℝ) := θ / (1 - θ) + 1 / d
def q (θ d : ℝ) (u : ℝ) := u^2 * precision θ d
private def a (θ d : ℝ) := θ / √(θ * (1-θ)) / √(precision θ d)
private def b (θ d : ℝ) := 1 / √d / √(precision θ d)
private def scale (θ d : ℝ) (i : κ) := √(1 + q θ d (s i))
private def f (θ d : ℝ) (i : κ) := (scale s θ d i)⁻¹
private def g (θ d : ℝ) (i : κ) := s i * √(precision θ d) / scale s θ d i

private theorem precision_pos (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) :
    0 < precision θ d := by
  have := sub_pos.mpr ht'
  unfold precision
  positivity

private theorem params (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) :
    a θ d ^ 2 + b θ d ^ 2 = 1 ∧
    √(θ*(1-θ)) * a θ d * √(precision θ d) = θ ∧
    √d * b θ d * √(precision θ d) = 1 := by
  have h := sub_pos.mpr ht'
  have hp := precision_pos ht ht' hd
  unfold a b
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, div_pow, div_pow, div_pow, sq_sqrt hp.le, sq_sqrt hd.le,
      sq_sqrt (by positivity : 0 ≤ θ*(1-θ)), ← add_div, div_eq_iff hp.ne', one_mul]
    unfold precision
    field_simp
  · field_simp
  · field_simp

omit [Fintype κ] in
private theorem coeff (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) (i : κ) :
    f s θ d i ^ 2 + g s θ d i ^ 2 = 1 := by
  have hp := precision_pos ht ht' hd
  have hq : 0 ≤ q θ d (s i) := mul_nonneg (sq_nonneg _) hp.le
  unfold f g scale
  rw [← one_div, div_pow, div_pow, mul_pow, sq_sqrt hp.le, sq_sqrt (by positivity),
    ← add_div, div_eq_iff (by positivity), one_mul, one_pow]
  rfl

/-- The input is the original noise Z followed by the two independent
standard noises for the pilot and the later reading. -/
abbrev Raw (E : Type*) := E × E × E

private def fresh (θ d : ℝ) (w : E × E) :=
  (a θ d • w.1 + b θ d • w.2, b θ d • w.1 - a θ d • w.2)

private def stage (θ d : ℝ) (w : Raw E) :=
  rotate e (f s θ d) (g s θ d) (w.1, (fresh θ d w.2).1)

/-- The normalized residual of Z. On an unpaired coordinate set the sine to zero. -/
def noise (θ d : ℝ) (w : Raw E) := (stage e s θ d w).1

private def rest (θ d : ℝ) (w : Raw E) := ((stage e s θ d w).2, (fresh θ d w.2).2)

/-- All three retained noises, in the order X, K, H. -/
def keep (θ d : ℝ) (w : Raw E) (x : E) :=
  let z := diag e c x - diag e s w.1
  (x, θ • z + √(θ*(1-θ)) • w.2.1, z + √d • w.2.2)

private def recover (θ d : ℝ) (w : E × E) (x : E) :=
  let y := diag e (scale s θ d) w.1
  (x, θ • diag e c x + √(θ*(1-θ)) • (b θ d • w.2 - a θ d • y),
      diag e c x + √d • (-a θ d • w.2 - b θ d • y))

theorem unchanged (i : κ) (hi : s i = 0) (θ d : ℝ) (w : Raw E) :
    ⟪e i, noise e s θ d w⟫ = ⟪e i, w.1⟫ := by
  simp [noise, stage, rotate, mix, inner_add_right, diag_inner, f, g, scale, q, hi]

private theorem residual (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) (w : Raw E) :
    diag e (scale s θ d) (rest e s θ d w).1 =
      √(precision θ d) • diag e s w.1 - (fresh θ d w.2).1 := by
  apply e.repr.injective
  ext i
  have hp := precision_pos ht ht' hd
  have hs : 0 < scale s θ d i := by unfold scale q; positivity
  simp only [OrthonormalBasis.repr_apply_apply, rest, stage, rotate, diag_inner,
    inner_sub_right, real_inner_smul_right, f, g]
  field_simp

private theorem recover_eq (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) (w : Raw E) (x : E) :
    recover e c s θ d (rest e s θ d w) x = keep e c s θ d w x := by
  obtain ⟨hab, ha, hb⟩ := params ht ht' hd
  simp only [recover, keep, residual e s ht ht' hd, Prod.mk.injEq, true_and]
  constructor
  · apply e.repr.injective
    ext i
    simp only [OrthonormalBasis.repr_apply_apply, rest, fresh, inner_add_right,
      inner_sub_right, real_inner_smul_right]
    linear_combination √(θ * (1-θ)) * ⟪e i, w.2.1⟫ * hab -
      ⟪e i, diag e s w.1⟫ * ha
  · apply e.repr.injective
    ext i
    simp only [OrthonormalBasis.repr_apply_apply, rest, fresh, inner_add_right,
      inner_sub_right, real_inner_smul_right]
    linear_combination √d * ⟪e i, w.2.2⟫ * hab - ⟪e i, diag e s w.1⟫ * hb

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E
local notation "γ₂" => Measure.prod (stdGaussian E) (stdGaussian E)

/-- The three independent standard inputs. The fourth input X can be
kept with any independent auxiliary data. -/
def law (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (Raw E) :=
  (stdGaussian E).prod ((stdGaussian E).prod (stdGaussian E))

instance : IsProbabilityMeasure (law E) := by unfold law; infer_instance

private theorem fresh_law (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) :
    MeasurePreserving (fresh θ d) γ₂ γ₂ := by
  have hh : HasLaw (fresh θ d) γ₂ γ₂ :=
    Letters.Heated.rotation measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
      (indepFun_prod measurable_id measurable_id) (params ht ht' hd).1
  exact hh.measurePreserving (by unfold fresh; fun_prop)

private theorem separate (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) :
    MeasurePreserving (fun w => (noise e s θ d w, rest e s θ d w)) (law E) ((γ).prod γ₂) := by
  have hr := (rotate_law e (coeff s ht ht' hd)).measurePreserving
    (by unfold rotate mix; fun_prop)
  have ha := measurePreserving_prodAssoc γ γ γ
  exact ha.comp ((hr.prod (MeasurePreserving.id γ)).comp
    ((ha.symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id γ).prod (fresh_law ht ht' hd))))

theorem noise_law (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) :
    MeasurePreserving (noise e s θ d) (law E) γ := by
  have he := measurePreserving_fst.comp (separate e s ht ht' hd)
  exact he

section Auxiliary

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → E)

/-- Joint independence holds with arbitrary extra randomness, including
the words and the random seeds from which labels are sampled. -/
theorem independent (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) (hX : Measurable X) :
    IndepFun (fun w => noise e s θ d w.1)
      (fun w => (keep e c s θ d w.1 (X w.2), w.2)) ((law E).prod μ) := by
  have hj : MeasurePreserving
      (fun w : Raw E × Ω => (noise e s θ d w.1, (rest e s θ d w.1, w.2)))
      ((law E).prod μ) ((γ).prod ((γ₂).prod μ)) :=
    (measurePreserving_prodAssoc γ γ₂ μ).comp
      ((separate e s ht ht' hd).prod (MeasurePreserving.id μ))
  have hfst := (measurePreserving_fst.comp hj).hasLaw
  have hsnd := (measurePreserving_snd.comp hj).hasLaw
  have hi : IndepFun (fun w => noise e s θ d w.1)
      (fun w => (rest e s θ d w.1, w.2)) ((law E).prod μ) :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr hj.hasLaw
  let R (w : (E × E) × Ω) := (recover e c s θ d w.1 (X w.2), w.2)
  have hm : Measurable R := by unfold R recover; fun_prop
  simpa only [Function.comp_def, id_eq, R, recover_eq e c s ht ht' hd] using
    hi.comp measurable_id hm

end Auxiliary

section Cost

private theorem axis_second (i : κ) : (∫ x, ⟪e i, x⟫ ^ 2 ∂γ) = 1 := by
  have he := variance_dual_stdGaussian (innerSL ℝ (e i))
  rw [variance_eq_integral (innerSL ℝ (e i)).continuous.aemeasurable,
    integral_strongDual_stdGaussian, innerSL_apply_norm, e.norm_eq_one, one_pow] at he
  simpa only [sub_zero, innerSL_apply_apply] using he

variable {u v : κ → ℝ}

private theorem axis_cost (i : κ) (hu : ∀ j, (u j)^2 + (v j)^2 = 1) :
    (∫ w : E × E, ⟪e i, w.1 - mix e u v w⟫^2 ∂γ₂) = 2 * (1 - u i) := by
  have hi : MemLp (fun x : E => x) 2 γ := IsGaussian.memLp_two_id
  have hj : MemLp (fun x : E => ⟪e i, x⟫) 2 γ := hi.const_inner (e i)
  have hz : MemLp (fun w : E × E => ⟪e i, w.1⟫) 2 γ₂ := hj.comp_fst γ
  have hw : MemLp (fun w => ⟪e i, mix e u v w⟫) 2 γ₂ := (mix_law e hu).memLp_comp hj
  have hm := rotate_pair e i hu hi 1 0
  simp only [one_smul, mul_one, sub_zero, proj_eq, real_inner_smul_left, real_inner_smul_right, mul_assoc,
    ← sq, integral_const_mul, axis_second] at hm
  have hp : (∫ w : E × E, ⟪e i, w.1⟫ ^ 2 ∂γ₂) = 1 := by
    rw [integral_fun_fst (fun x => ⟪e i, x⟫ ^ 2), probReal_univ, one_smul, axis_second]
  have hq : (∫ w, ⟪e i, mix e u v w⟫ ^ 2 ∂γ₂) = 1 :=
    ((mix_law e hu).integral_comp hj.integrable_sq.aestronglyMeasurable).trans (axis_second e i)
  have hc : Integrable (fun w : E × E => ⟪e i, w.1⟫ * ⟪e i, mix e u v w⟫) γ₂ :=
    hz.integrable_mul hw
  have he (w : E × E) : ⟪e i, w.1 - mix e u v w⟫ ^ 2 =
      (⟪e i, w.1⟫ ^ 2 + ⟪e i, mix e u v w⟫ ^ 2) - 2 * (⟪e i, w.1⟫ * ⟪e i, mix e u v w⟫) := by
    rw [inner_sub_right]
    ring
  simp_rw [he]
  rw [integral_sub (hz.integrable_sq.fun_add hw.integrable_sq) (hc.const_mul _),
    integral_add hz.integrable_sq hw.integrable_sq, integral_const_mul, hp, hq, hm]
  ring

private theorem mix_cost (hu : ∀ j, (u j)^2 + (v j)^2 = 1) :
    (∫ w : E × E, ‖w.1 - mix e u v w‖^2 ∂γ₂) = ∑ i, 2 * (1 - u i) := by
  have hi : MemLp (fun x : E => x) 2 γ := IsGaussian.memLp_two_id
  have he : MemLp (fun w : E × E => w.1 - mix e u v w) 2 γ₂ :=
    (hi.comp_fst γ).sub ((mix_law e hu).memLp_comp hi)
  simp_rw [← e.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ => (he.const_inner (𝕜 := ℝ) (e i)).integrable_sq)]
  exact sum_congr rfl fun i _ => axis_cost e i hu

theorem cost_integrable (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) :
    Integrable (fun w => ‖w.1 - noise e s θ d w‖^2) (law E) := by
  have hi : MemLp (fun x : E => x) 2 γ := IsGaussian.memLp_two_id
  exact ((hi.comp_fst γ₂).sub (hi.comp_measurePreserving
    (noise_law e s ht ht' hd))).norm.integrable_sq

/-- Exact squared transport cost summed over all paired coordinates. -/
theorem cost_eq (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) :
    (∫ w, ‖w.1 - noise e s θ d w‖^2 ∂law E) =
      ∑ i, 2 * (1 - 1 / √(1 + q θ d (s i))) := by
  have h := measurePreserving_fst.comp (fresh_law (E := E) ht ht' hd)
  have hp : MeasurePreserving (fun w : Raw E => (w.1, (fresh θ d w.2).1)) (law E) γ₂ :=
    (MeasurePreserving.id γ).prod h
  have hm : Measurable (mix e (f s θ d) (g s θ d)) := by unfold mix; fun_prop
  have he := hp.hasLaw.integral_comp (f := fun w => ‖w.1 - mix e (f s θ d) (g s θ d) w‖^2)
    (by fun_prop)
  rw [mix_cost e (coeff s ht ht' hd)] at he
  simpa only [noise, stage, rotate, Function.comp_apply, f, scale, one_div] using he

theorem cost_le (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) :
    (∫ w, ‖w.1 - noise e s θ d w‖^2 ∂law E) ≤
      2 * (θ / (1 - θ) + 1 / d) * ∑ i, (s i)^2 := by
  rw [cost_eq e s ht ht' hd, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hq : 0 ≤ q θ d (s i) := mul_nonneg (sq_nonneg _) (precision_pos ht ht' hd).le
  have hx : 1 ≤ √(1 + q θ d (s i)) := one_le_sqrt.mpr (by linarith)
  have he := sq_sqrt (by positivity : 0 ≤ 1 + q θ d (s i))
  have hr : 1 - 1 / √(1 + q θ d (s i)) ≤ q θ d (s i) := by
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hx)]
  change _ ≤ 2 * precision θ d * (s i)^2
  unfold q at hr ⊢
  linarith only [hr]

end Cost

/-- Joint coupling on the full sample space. Taking the auxiliary
space to include an independent standard X gives the four-noise
experiment. The retained variables can be postprocessed together. -/
theorem innovation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → E) (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d) (hX : Measurable X) :
    let P := (law E).prod μ
    let Z' := fun w : Raw E × Ω => noise e s θ d w.1
    let cost := fun w : Raw E × Ω => ‖w.1.1 - Z' w‖^2
    MeasurePreserving Z' P γ ∧
    IndepFun Z' (fun w => (keep e c s θ d w.1 (X w.2), w.2)) P ∧
    Integrable cost P ∧
    (∫ w, cost w ∂P) = ∑ i, 2 * (1 - 1 / √(1 + q θ d (s i))) ∧
    (∫ w, cost w ∂P) ≤ 2 * (θ / (1 - θ) + 1 / d) * ∑ i, (s i)^2 := by
  dsimp only
  refine ⟨(noise_law e s ht ht' hd).comp measurePreserving_fst,
    independent e c s μ X ht ht' hd hX, (cost_integrable e s ht ht' hd).comp_fst μ, ?_⟩
  rw [integral_fun_fst (fun w => ‖w.1 - noise e s θ d w‖^2), probReal_univ, one_smul]
  exact ⟨cost_eq e s ht ht' hd, cost_le e s ht ht' hd⟩

end Six.Innovation
