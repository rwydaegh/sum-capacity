import Letters.SharedNoise
import Letters.SenderRegression

/-! The two receivers at the center of the comparison. The signal units
already include the gains and the reflection. The two fresh Gaussian
vectors are sampled after the original noises. -/

noncomputable section

namespace Letters.HeatLaw

open MeasureTheory ProbabilityTheory InformationTheory Channel Real
open scoped ENNReal

variable {n : ℕ} (u v : Sender n)

local notation "γ" => stdGaussian (Space n)

abbrev Sample := (SharedNoise.Sample u v × Space n) × Space n

def law : Measure (Sample u v) := ((SharedNoise.law u v).prod γ).prod γ

instance law_probability : IsProbabilityMeasure (law u v) := by
  unfold law
  infer_instance

def I (w : Sample u v) := w.1.1.1.1

def K (w : Sample u v) := w.1.1.1.2

def G (w : Sample u v) := w.1.1.2.1

def J (t : ℝ) (w : Sample u v) := SharedNoise.correlated (√(1 - t)) w.1.1.2

def N (w : Sample u v) := w.1.2

def M (w : Sample u v) := w.2

def S (t : ℝ) (w : Sample u v) := u.obs t (I u v w) (G u v w)

def T (t : ℝ) (w : Sample u v) := v.obs 1 (K u v w) (J u v t w)

def add (r : ℝ) (p : (u.W × Space n) × Space n) :=
  (p.1.1, p.1.2 + √r • p.2)

def U (t a : ℝ) (w : Sample u v) := add u (a - t) (S u v t w, M u v w)

def C (t a : ℝ) (w : Sample u v) := add v (a - 1) (T u v t w, N u v w)

/-- The two final noises in standard units. -/
def P (t a : ℝ) (w : Sample u v) :=
  (√t / √a) • G u v w + (√(a - t) / √a) • M u v w

def Q (t a : ℝ) (w : Sample u v) :=
  (√a)⁻¹ • J u v t w + (√(a - 1) / √a) • N u v w

/-- The orthogonal complement of the second final noise. -/
def G₀ (t a : ℝ) (w : Sample u v) :=
  √(1 - 1 / a) • J u v t w - (√a)⁻¹ • N u v w

theorem measurable_I : Measurable (I u v) := by unfold I; fun_prop

theorem measurable_K : Measurable (K u v) := by unfold K; fun_prop

theorem measurable_G : Measurable (G u v) := by unfold G; fun_prop

theorem measurable_J (t : ℝ) : Measurable (J u v t) :=
  (SharedNoise.measurable_correlated _).comp (by fun_prop)

theorem measurable_N : Measurable (N u v) := by unfold N; fun_prop

theorem measurable_M : Measurable (M u v) := by unfold M; fun_prop

theorem measurable_S (t : ℝ) : Measurable (S u v t) :=
  (u.measurable_obs t).comp ((measurable_I u v).prodMk (measurable_G u v))

theorem measurable_T (t : ℝ) : Measurable (T u v t) :=
  (v.measurable_obs 1).comp ((measurable_K u v).prodMk (measurable_J u v t))

theorem measurable_add (r : ℝ) : Measurable (add u r) := by unfold add; fun_prop

theorem measurable_U (t a : ℝ) : Measurable (U u v t a) :=
  (measurable_add _ _).comp ((measurable_S u v t).prodMk (measurable_M u v))

theorem measurable_C (t a : ℝ) : Measurable (C u v t a) :=
  (measurable_add _ _).comp ((measurable_T u v t).prodMk (measurable_N u v))

theorem measurable_P (t a : ℝ) : Measurable (P u v t a) := by
  unfold P G M
  fun_prop

theorem measurable_Q (t a : ℝ) : Measurable (Q u v t a) := by
  unfold Q J N SharedNoise.correlated
  fun_prop

theorem measurable_G₀ (t a : ℝ) : Measurable (G₀ u v t a) := by
  unfold G₀ J N SharedNoise.correlated
  fun_prop

variable {t a : ℝ}

theorem U_eq (t : ℝ) (ha : 2 ≤ a) (w : Sample u v) :
    U u v t a w = u.obs a (I u v w) (P u v t a w) := by
  have h : √a ≠ 0 := (sqrt_pos.mpr (by linarith : 0 < a)).ne'
  simp only [U, S, Sender.obs, add, P, smul_add, smul_smul, mul_div_cancel₀ _ h, add_assoc]

theorem C_eq (t : ℝ) (ha : 2 ≤ a) (w : Sample u v) :
    C u v t a w = v.obs a (K u v w) (Q u v t a w) := by
  have h : √a ≠ 0 := (sqrt_pos.mpr (by linarith : 0 < a)).ne'
  simp only [C, T, Sender.obs, add, Q, sqrt_one, one_smul, smul_add, smul_smul,
    mul_inv_cancel₀ h, mul_div_cancel₀ _ h, add_assoc]

private theorem rho_sq (ht : 0 < t) (ht' : t ≤ 1) : √(1 - t) ^ 2 ≤ 1 := by
  rw [sq_sqrt (sub_nonneg.mpr ht')]
  linarith

theorem measurePreserving_base :
    MeasurePreserving (fun w : Sample u v => w.1.1) (law u v) (SharedNoise.law u v) := by
  unfold law
  exact measurePreserving_fst.comp measurePreserving_fst

theorem measurePreserving_N :
    MeasurePreserving (N u v) (law u v) γ := by
  unfold law
  exact measurePreserving_snd.comp measurePreserving_fst

theorem measurePreserving_M :
    MeasurePreserving (M u v) (law u v) γ := by
  unfold law
  exact measurePreserving_snd

theorem measurePreserving_IG :
    MeasurePreserving (fun w => (I u v w, G u v w)) (law u v) u.law := by
  have h : MeasurePreserving (fun w => (w.1.1, w.2.1)) (SharedNoise.law u v) u.law :=
    measurePreserving_fst.prod measurePreserving_fst
  exact h.comp (measurePreserving_base u v)

theorem map_G : (law u v).map (G u v) = γ := by
  have h : MeasurePreserving Prod.snd u.law γ := measurePreserving_snd
  exact (h.comp (measurePreserving_IG u v)).map_eq

private theorem right_input (ht : 0 < t) (ht' : t ≤ 1) :
    MeasurePreserving (fun w => (w.1.2, SharedNoise.correlated (√(1 - t)) w.2))
      (SharedNoise.law u v) v.law :=
  measurePreserving_snd.prod
    ((SharedNoise.correlated_law (rho_sq ht ht')).measurePreserving
      (SharedNoise.measurable_correlated _))

theorem measurePreserving_KJ (ht : 0 < t) (ht' : t ≤ 1) :
    MeasurePreserving (fun w => (K u v w, J u v t w)) (law u v) v.law :=
  (right_input u v ht ht').comp (measurePreserving_base u v)


private theorem independent_pair {Ω E F : Type}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure Ω} {ν : Measure E} {ξ : Measure F}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {X : Ω → E} {Y : Ω → F}
    (h : MeasurePreserving (fun w => (X w, Y w)) μ (ν.prod ξ)) :
    IndepFun X Y μ := by
  have hx : MeasurePreserving X μ ν := measurePreserving_fst.comp h
  have hy : MeasurePreserving Y μ ξ := measurePreserving_snd.comp h
  rw [indepFun_iff_map_prod_eq_prod_map_map hx.measurable.aemeasurable
    hy.measurable.aemeasurable, hx.map_eq, hy.map_eq]
  exact h.map_eq

theorem measurePreserving_KJN (ht : 0 < t) (ht' : t ≤ 1) :
    MeasurePreserving (fun w => ((K u v w, J u v t w), N u v w)) (law u v) (v.law.prod γ) := by
  unfold law
  exact ((right_input u v ht ht').prod (MeasurePreserving.id γ)).comp measurePreserving_fst

theorem indep_KJ_N (ht : 0 < t) (ht' : t ≤ 1) :
    IndepFun (fun w => (K u v w, J u v t w)) (N u v) (law u v) :=
  independent_pair (measurePreserving_KJN u v ht ht')

private theorem base_N :
    IndepFun (fun w : Sample u v => w.1.1) (N u v) (law u v) := by
  have h : MeasurePreserving (fun w : Sample u v => (w.1.1, N u v w))
      (law u v) ((SharedNoise.law u v).prod γ) := measurePreserving_fst
  exact independent_pair h

theorem indep_N (t : ℝ) :
    IndepFun (fun w => (S u v t w, T u v t w)) (N u v) (law u v) := by
  have hs : Measurable (fun w : SharedNoise.Sample u v => u.obs t w.1.1 w.2.1) :=
    (u.measurable_obs t).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))
  exact (base_N u v).comp (hs.prodMk (SharedNoise.measurable_second _ _ (√(1 - t))))
    measurable_id

theorem indep_M (t a : ℝ) :
    IndepFun (fun w => ((S u v t w, C u v t a w), T u v t w)) (M u v) (law u v) := by
  let s := fun w : SharedNoise.Sample u v × Space n => u.obs t w.1.1.1 w.1.2.1
  let y := fun w : SharedNoise.Sample u v × Space n =>
    SharedNoise.second u v (√(1 - t)) w.1
  have hs : Measurable s := (u.measurable_obs t).comp
    (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).comp measurable_fst))
  have hy : Measurable y := (SharedNoise.measurable_second _ _ _).comp measurable_fst
  have hc := (measurable_add v (a - 1)).comp (hy.prodMk measurable_snd)
  unfold law
  exact indepFun_prod ((hs.prodMk hc).prodMk hy) measurable_id

private theorem flip_additions :
    MeasurePreserving (fun w : Sample u v => ((w.1.1, w.2), w.1.2))
      (law u v) (law u v) := by
  let μ := SharedNoise.law u v
  have h := measurePreserving_prodAssoc μ γ γ
  exact (h.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp h)

theorem indep_U_N (t a : ℝ) : IndepFun (U u v t a) (N u v) (law u v) := by
  have h : IndepFun (fun w : Sample u v => (w.1.1, w.2)) (N u v) (law u v) :=
    independent_pair (ν := (SharedNoise.law u v).prod γ) (ξ := γ) (flip_additions u v)
  have hs : Measurable (fun w : SharedNoise.Sample u v × Space n => u.obs t w.1.1.1 w.1.2.1) :=
    (u.measurable_obs t).comp
    (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).comp measurable_fst))
  exact h.comp ((measurable_add u (a - t)).comp (hs.prodMk measurable_snd)) measurable_id

section Rotation

private def rotate (x y : ℝ) (z : Space n × Space n) :=
  (x • z.1 + y • z.2, y • z.1 - x • z.2)

private theorem rotate_preserving {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    MeasurePreserving (rotate (n := n) x y) (Measure.prod γ γ) (Measure.prod γ γ) := by
  have he : HasLaw (rotate x y) (Measure.prod γ γ) (Measure.prod γ γ) :=
    Heated.rotation measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
      (indepFun_prod measurable_id measurable_id) h
  exact he.measurePreserving (by unfold rotate; fun_prop)

private theorem rotate_after {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    MeasurePreserving (fun w : (E × Space n) × Space n =>
      ((w.1.1, x • w.1.2 + y • w.2), y • w.1.2 - x • w.2))
      ((μ.prod γ).prod γ) ((μ.prod γ).prod γ) := by
  have ha := measurePreserving_prodAssoc μ γ γ
  exact (ha.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod (rotate_preserving h)).comp ha)

private theorem heat_sq (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) :
    (√t / √a)^2 + (√(a-t) / √a)^2 = 1 := by
  have ha' : 0 < a := by linarith
  rw [div_pow, div_pow, sq_sqrt ht.le, sq_sqrt ha'.le, sq_sqrt (by linarith : 0 ≤ a - t),
    ← add_div, div_eq_iff ha'.ne']
  ring

theorem measurePreserving_IP (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) :
    MeasurePreserving (fun w => (I u v w, P u v t a w)) (law u v) u.law := by
  have h : MeasurePreserving (fun w => (w.1.1, w.2.1)) (SharedNoise.law u v) u.law :=
    measurePreserving_fst.prod measurePreserving_fst
  have hi : MeasurePreserving (fun w => ((I u v w, G u v w), M u v w))
      (law u v) (u.law.prod γ) := by
    unfold law
    exact (h.comp measurePreserving_fst).prod (MeasurePreserving.id γ)
  have hr := rotate_after (n := n) u.joint.dist (heat_sq ht ht' ha)
  exact measurePreserving_fst.comp (hr.comp hi)

private theorem innovation (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) :
    MeasurePreserving (fun w => ((K u v w, Q u v t a w), G₀ u v t a w))
      (law u v) (v.law.prod γ) := by
  have hr := heat_sq one_pos le_rfl ha
  rw [sqrt_one, one_div] at hr
  have he : √(1 - 1 / a) = √(a - 1) / √a := by
    rw [← sqrt_div (by linarith : 0 ≤ a - 1), sub_div, div_self (by linarith : a ≠ 0)]
  unfold G₀
  rw [he]
  exact (rotate_after (n := n) v.joint.dist hr).comp (measurePreserving_KJN u v ht ht')

theorem measurePreserving_KQ (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) :
    MeasurePreserving (fun w => (K u v w, Q u v t a w)) (law u v) v.law :=
  measurePreserving_fst.comp (innovation u v ht ht' ha)

theorem map_G₀ (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) :
    (law u v).map (G₀ u v t a) = γ :=
  (measurePreserving_snd.comp (innovation u v ht ht' ha)).map_eq

theorem indep_G₀ (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) :
    IndepFun (C u v t a) (G₀ u v t a) (law u v) := by
  rw [show C u v t a = fun w => v.obs a (K u v w) (Q u v t a w) from funext (C_eq u v t ha)]
  exact (independent_pair (innovation u v ht ht' ha)).comp (v.measurable_obs a) measurable_id

end Rotation


section Information

/-- Keeping the sender labels, the two unheated outputs give exactly
the center law before either fresh noise is drawn. -/
theorem map_ST (a g : ℝ) :
    let x := u.mul (√g)
    let y := v.mul (-a)
    (law x y).map (fun w => (S x y (√g) w, T x y (√g) w)) =
      SharedNoise.centerLaw u v a g := by
  intro x y
  let f := fun w : SharedNoise.Sample x y =>
    (x.obs (√g) w.1.1 w.2.1, SharedNoise.second x y (√(1 - √g)) w)
  have hf : Measurable f := ((x.measurable_obs _).comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      (SharedNoise.measurable_second _ _ _)
  have h := measurePreserving_base x y
  change (law x y).map (f ∘ fun w : Sample x y => w.1.1) = _
  rw [← Measure.map_map hf h.measurable, h.map_eq]
  rfl

theorem info_center (a g : ℝ) :
    let x := u.mul (√g)
    let y := v.mul (-a)
    let μ := SharedNoise.centerLaw u v a g
    ScoreTest.info (law x y) (S x y (√g)) (T x y (√g)) = klDiv μ (μ.fst.prod μ.snd) := by
  intro x y μ
  have he := map_ST u v a g
  dsimp only at he
  let f := fun ν : Measure ((x.W × Space n) × (y.W × Space n)) => klDiv ν (ν.fst.prod ν.snd)
  apply Eq.trans _ (congrArg f he)
  unfold f
  rw [Measure.fst_map_prodMk (measurable_S x y (√g)) (measurable_T x y (√g)),
    Measure.snd_map_prodMk (measurable_S x y (√g)) (measurable_T x y (√g))]
  rfl

/-- Mutual information in nats, with the original signal gains. -/
theorem info_shared {a g : ℝ} (hg : 1 / 4 ≤ g) (hg' : g ≤ 1) :
    let x := u.mul (√g)
    let y := v.mul (-a)
    let L := ScoreTest.info (law x y) (S x y (√g)) (T x y (√g))
    L ≠ ∞ ∧ L.toReal = ∑ i, u.r.prob i * ∑ j, v.r.prob j *
      PrivateComparison.sharedAt (u.q i) (v.q j) u.X v.X a g 0 := by
  dsimp only
  have he := info_center u v a g
  dsimp only at he
  rw [he]
  exact SharedNoise.center_shared u v a hg hg'

end Information


section Pairs

open SharedNoise (correlated)

private def turn (ρ : ℝ) (z : Space n × Space n) :=
  rotate ρ (√(1 - ρ^2)) z

private theorem turn_preserving {ρ : ℝ} (h : ρ ^ 2 ≤ 1) :
    MeasurePreserving (turn (n := n) ρ) (Measure.prod γ γ) (Measure.prod γ γ) := by
  apply rotate_preserving
  rw [sq_sqrt (sub_nonneg.mpr h)]
  ring

private theorem turn_back {ρ : ℝ} (h : ρ ^ 2 ≤ 1) (z : Space n × Space n) :
    correlated ρ (turn ρ z) = z.1 := by
  ext i
  simp [correlated, turn, rotate]
  linear_combination z.1 i * sq_sqrt (sub_nonneg.mpr h)

private def combine (x y : ℝ) (w : SharedNoise.Sample u v × Space n) : SharedNoise.Sample u v :=
  (w.1.1, w.1.2.1, x • w.1.2.2 + y • w.2)

private theorem combine_preserving {x y : ℝ} (h : x^2 + y^2 = 1) :
    MeasurePreserving (combine u v x y) ((SharedNoise.law u v).prod γ) (SharedNoise.law u v) := by
  let μ := u.joint.dist.prod v.joint.dist
  have ha := measurePreserving_prodAssoc μ γ γ
  have hr := rotate_after (n := n) (μ.prod γ) h
  exact ha.comp (measurePreserving_fst.comp
    (hr.comp ((ha.symm MeasurableEquiv.prodAssoc).prod (MeasurePreserving.id γ))))

/-- With the unheated noise first, combine the two independent terms
in the heated noise that remain after removing its regression. -/
private theorem residual_parameters {ρ : ℝ} (hρ : ρ^2 ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) :
    let r := ρ * √(t / a)
    let b := √(1 - r ^ 2)
    r^2 ≤ 1 ∧ 0 < b ∧
      (√(t/a) * √(1 - ρ^2) / b)^2 + (√(a-t) / √a / b)^2 = 1 := by
  intro r b
  have ha' : 0 < a := by linarith
  have hx : √(t/a)^2 = t/a := sq_sqrt (by positivity)
  have hr : r ^ 2 < 1 := by
    unfold r
    rw [mul_pow, hx]
    exact (mul_le_of_le_one_left (by positivity) hρ).trans_lt
      ((div_lt_one ha').mpr (by linarith))
  have hb : 0 < b := sqrt_pos.mpr (sub_pos.mpr hr)
  have hsq := heat_sq ht ht' ha
  rw [← sqrt_div ht.le] at hsq
  refine ⟨hr.le, hb, ?_⟩
  rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity), one_mul,
    show b^2 = 1 - r^2 from sq_sqrt (sub_nonneg.mpr hr.le), mul_pow,
    sq_sqrt (sub_nonneg.mpr hρ)]
  unfold r
  linear_combination hsq

private def heated (ρ t a : ℝ) (w : SharedNoise.Sample u v × Space n) : SharedNoise.Sample u v :=
  (w.1.1, (√t / √a) • correlated ρ w.1.2 + (√(a-t) / √a) • w.2, w.1.2.1)

private theorem measurable_heated (ρ t a : ℝ) : Measurable (heated u v ρ t a) := by
  unfold heated correlated
  fun_prop

private def paired (ρ : ℝ) (w : SharedNoise.Sample u v) : SharedNoise.Sample u v :=
  (w.1, w.2.1, correlated ρ w.2)

private theorem measurable_paired (ρ : ℝ) : Measurable (paired u v ρ) := by
  unfold paired correlated
  fun_prop

private theorem map_heated {ρ : ℝ} (hρ : ρ^2 ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) :
    ((SharedNoise.law u v).prod γ).map (heated u v ρ t a) =
      (SharedNoise.law u v).map (paired u v (ρ * √(t/a))) := by
  let r := ρ * √(t/a)
  let b := √(1 - r ^ 2)
  let x := √(t/a) * √(1 - ρ^2) / b
  let y := √(a-t) / √a / b
  obtain ⟨hr, hb, hxy⟩ := residual_parameters hρ ht ht' ha
  have hw : MeasurePreserving (Prod.map id (turn r)) (SharedNoise.law u v) (SharedNoise.law u v) :=
    (MeasurePreserving.id (u.joint.dist.prod v.joint.dist)).prod (turn_preserving hr)
  have hp := hw.comp (combine_preserving u v hxy)
  conv_rhs => rw [← hp.map_eq, Measure.map_map (measurable_paired _ _ _) hp.measurable]
  congr 1
  funext w
  change _ = (w.1.1, correlated r (combine u v x y w).2,
    correlated r (turn r (combine u v x y w).2))
  rw [turn_back hr]
  change (w.1.1, (√t / √a) • correlated ρ w.1.2 + (√(a-t) / √a) • w.2, w.1.2.1) =
    (w.1.1, r • w.1.2.1 + b • (x • w.1.2.2 + y • w.2), w.1.2.1)
  have h₁ : b * x = √(t/a) * √(1 - ρ^2) := mul_div_cancel₀ _ hb.ne'
  have h₂ : b * y = √(a-t) / √a := mul_div_cancel₀ _ hb.ne'
  simp only [correlated, smul_add, smul_smul, h₁, h₂, ← sqrt_div ht.le,
    show r = √(t/a) * ρ from mul_comm _ _, add_assoc]


/-- Standardized heated first noise and the original second noise,
jointly with both label and input draws. -/
theorem map_PJ (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) :
    (law u v).map (fun w => ((I u v w, K u v w), P u v t a w, J u v t w)) =
      (SharedNoise.law u v).map (fun p =>
        (p.1, p.2.1, correlated (√(1 - t) * √(t / a)) p.2)) := by
  let ρ := √(1 - t)
  have hρ := rho_sq ht ht'
  have h : MeasurePreserving (Prod.map id (turn ρ)) (SharedNoise.law u v) (SharedNoise.law u v) :=
    (MeasurePreserving.id (u.joint.dist.prod v.joint.dist)).prod (turn_preserving hρ)
  have hw : MeasurePreserving (fun w : Sample u v =>
      ((w.1.1.1, turn ρ w.1.1.2), w.2)) (law u v) ((SharedNoise.law u v).prod γ) := by
    unfold law
    exact (h.comp measurePreserving_fst).prod (MeasurePreserving.id γ)
  refine Eq.trans ?_ (map_heated u v hρ ht ht' ha)
  rw [← hw.map_eq, Measure.map_map (measurable_heated _ _ _ _ _) hw.measurable]
  congr 1
  funext w
  change _ = (w.1.1.1, (√t / √a) • correlated ρ (turn ρ w.1.1.2) +
    (√(a-t) / √a) • w.2, (turn ρ w.1.1.2).1)
  rw [turn_back hρ]
  rfl

/-- The other order of the same experiment. The heated observation is
again listed first, so the two sender draws are exchanged. -/
theorem map_QG (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a) :
    (law u v).map (fun w => ((K u v w, I u v w), Q u v t a w, G u v w)) =
      (SharedNoise.law v u).map (fun p =>
        (p.1, p.2.1, correlated (√(1 - t) * √(1 / a)) p.2)) := by
  have h : MeasurePreserving (Prod.map Prod.swap id)
      (SharedNoise.law u v) (SharedNoise.law v u) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id (Measure.prod γ γ))
  have hw : MeasurePreserving (fun w : Sample u v =>
      (((K u v w, I u v w), w.1.1.2), w.1.2)) (law u v) ((SharedNoise.law v u).prod γ) := by
    unfold law
    exact (h.prod (MeasurePreserving.id γ)).comp measurePreserving_fst
  refine Eq.trans ?_ (map_heated v u (rho_sq ht ht') one_pos le_rfl ha)
  rw [← hw.map_eq, Measure.map_map (measurable_heated _ _ _ _ _) hw.measurable]
  simp only [Function.comp_def, heated, sqrt_one, one_div]
  rfl

private theorem integral_of_law {Ω Ω' E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → E} {g : Ω' → E}
    (hf : Measurable f) (hg : Measurable g) (he : μ.map f = ν.map g)
    {F : E → ℝ} (hF : Measurable F) :
    (∫ w, F (f w) ∂μ) = ∫ w, F (g w) ∂ν := by
  rw [← integral_map hf.aemeasurable hF.aestronglyMeasurable, he,
    integral_map hg.aemeasurable hF.aestronglyMeasurable]

private theorem measurable_test {F : (u.W × Space n) → (v.W × Space n) → ℝ}
    (hF : Measurable (Function.uncurry F)) (a b : ℝ) :
    Measurable (fun p : SharedNoise.Sample u v =>
      F (u.obs a p.1.1 p.2.1) (v.obs b p.1.2 p.2.2)) := by
  have hx : Measurable (fun p : SharedNoise.Sample u v => (p.1.1, p.2.1)) := by fun_prop
  have hy : Measurable (fun p : SharedNoise.Sample u v => (p.1.2, p.2.2)) := by fun_prop
  exact hF.comp (((u.measurable_obs a).comp hx).prodMk ((v.measurable_obs b).comp hy))

theorem integral_U_T (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a)
    {F : (u.W × Space n) → (v.W × Space n) → ℝ} (hF : Measurable (Function.uncurry F)) :
    (∫ w, F (U u v t a w) (T u v t w) ∂law u v) =
      ∫ p, F (u.obs a p.1.1 p.2.1)
        (v.obs 1 p.1.2 (correlated (√(1 - t) * √(t / a)) p.2)) ∂SharedNoise.law u v := by
  simp_rw [U_eq u v t ha]
  exact integral_of_law (((measurable_I u v).prodMk (measurable_K u v)).prodMk
    ((measurable_P u v t a).prodMk (measurable_J u v t))) (measurable_paired u v _)
    (map_PJ u v ht ht' ha) (measurable_test u v hF a 1)

theorem integral_C_S (ht : 0 < t) (ht' : t ≤ 1) (ha : 2 ≤ a)
    {F : (v.W × Space n) → (u.W × Space n) → ℝ} (hF : Measurable (Function.uncurry F)) :
    (∫ w, F (C u v t a w) (S u v t w) ∂law u v) =
      ∫ p, F (v.obs a p.1.1 p.2.1)
        (u.obs t p.1.2 (correlated (√(1 - t) * √(1 / a)) p.2)) ∂SharedNoise.law v u := by
  simp_rw [C_eq u v t ha]
  exact integral_of_law (((measurable_K u v).prodMk (measurable_I u v)).prodMk
    ((measurable_Q u v t a).prodMk (measurable_G u v))) (measurable_paired v u _)
    (map_QG u v ht ht' ha) (measurable_test v u hF a t)

end Pairs

end Letters.HeatLaw
