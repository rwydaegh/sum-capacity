import Letters.Channel
import Letters.GaussianRows
import Letters.GaussianChannel
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Gaussian superposition as an actual channel input. Both layers may have
zero power. The common vector itself is the label. -/
noncomputable section

namespace Letters.Channel.GaussianInputs

open MeasureTheory ProbabilityTheory Smoothed

variable {n : ℕ} {a b g p q u v : ℝ}

/-- The scaled standard Gaussian includes a point mass at zero when the
corresponding layer is absent. -/
def normal (n : ℕ) (p : ℝ) : Measure (Space n) :=
  (stdGaussian (Space n)).map (Real.sqrt p • ·)

instance normal_prob : IsProbabilityMeasure (normal n p) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_id.const_smul (Real.sqrt p)).aemeasurable).mpr inferInstance

theorem charFun_normal (hp : 0 ≤ p) (t : Space n) :
    charFun (normal n p) t = Complex.exp (-(p : ℂ) * ‖t‖ ^ 2 / 2) := by
  rw [normal, charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.ofReal_mul, mul_pow,
    ← Complex.ofReal_pow (Real.sqrt p), Real.sq_sqrt hp, neg_mul]

theorem scale (a : ℝ) (hp : 0 ≤ p) :
    MeasurePreserving (fun z : Space n => a • z) (normal n p) (normal n (a^2*p)) := by
  refine ⟨measurable_id.const_smul a, Measure.ext_of_charFun ?_⟩
  funext t
  rw [charFun_map_smul, charFun_normal hp, charFun_normal (mul_nonneg (sq_nonneg a) hp),
    norm_smul, Real.norm_eq_abs, Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow |a|,
    sq_abs, Complex.ofReal_mul, Complex.ofReal_pow]
  congr 1
  ring

abbrev Seed (n : ℕ) := Space n × Space n

def mix (a : ℝ) (z : Seed n) := z.1 + a • z.2

theorem mix_law (a : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    MeasurePreserving (mix a) ((normal n p).prod (normal n q)) (normal n (p + a^2*q)) := by
  have hx : HasLaw Prod.fst (normal n p) ((normal n p).prod (normal n q)) :=
    measurePreserving_fst.hasLaw
  have hy : HasLaw (fun z : Seed n => a • z.2) (normal n (a^2*q))
      ((normal n p).prod (normal n q)) :=
    (scale a hq).hasLaw.fun_comp measurePreserving_snd.hasLaw
  have hi : IndepFun Prod.fst (fun z : Seed n => a • z.2) ((normal n p).prod (normal n q)) :=
    indepFun_prod measurable_id (measurable_id.const_smul a)
  have hm : Measurable (mix (n := n) a) := measurable_fst.add (measurable_snd.const_smul a)
  let : IsProbabilityMeasure (((normal n p).prod (normal n q)).map (mix a)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm, Measure.ext_of_charFun ?_⟩
  have hv := mul_nonneg (sq_nonneg a) hq
  unfold mix
  rw [hi.charFun_map_fun_add_eq_mul hx.aemeasurable hy.aemeasurable, hx.map_eq, hy.map_eq]
  funext t
  rw [Pi.mul_apply, charFun_normal hp, charFun_normal hv, charFun_normal (add_nonneg hp hv),
    ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

def seeds (n : ℕ) (p u : ℝ) := (normal n (p-u)).prod (normal n u)

instance seeds_prob : IsProbabilityMeasure (seeds n p u) := by
  unfold seeds
  infer_instance

def signal (z : Seed n) := z.1 + z.2

theorem signal_law (hu : 0 ≤ u) (hp : u ≤ p) :
    MeasurePreserving signal (seeds n p u) (normal n p) := by
  have he : mix (n := n) 1 = signal := by funext z; simp [mix, signal]
  simpa only [he, one_pow, one_mul, sub_add_cancel, seeds] using
    (mix_law (n := n) 1 (sub_nonneg.mpr hp) hu)

theorem normal_energy (n : ℕ) (p : ℝ) :
    Integrable (fun z => ‖z‖^2) (normal n p) := by
  have hm : Measurable (fun z : Space n => ‖z‖^2) := by fun_prop
  have hs : Measurable (fun z : Space n => Real.sqrt p • z) := by fun_prop
  rw [normal, integrable_map_measure hm.aestronglyMeasurable hs.aemeasurable]
  have hi : Integrable (fun z : Space n => ‖z‖^2) (stdGaussian (Space n)) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp IsGaussian.memLp_two_id
  simpa only [Function.comp_def, norm_smul, mul_pow] using hi.const_mul (‖Real.sqrt p‖^2)

def input (n : ℕ) (hu : 0 ≤ u) (hp : u ≤ p) : Input n where
  Ω := Seed n
  μ := seeds n p u
  W := Space n
  label := Prod.fst
  X := signal
  measurable_label := measurable_fst
  measurable_X := measurable_fst.add measurable_snd
  energy := (signal_law hu hp).hasLaw.integrable_comp (normal_energy n p)

theorem power (hn : 0 < n) (hu : 0 ≤ u) (hp : u ≤ p) :
    (input n hu hp).power = p := by
  have hm : Measurable (fun z : Space n => ‖z‖^2) := by fun_prop
  have hs : Measurable (fun z : Space n => Real.sqrt p • z) := by fun_prop
  have he : (∫ z, ‖signal z‖^2 ∂seeds n p u) = p * (n : ℝ) := by
    refine ((signal_law hu hp).hasLaw.integral_comp hm.aestronglyMeasurable).trans ?_
    rw [normal, integral_map hs.aemeasurable hm.aestronglyMeasurable]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hu.trans hp)]
    rw [integral_const_mul, MarkFisher.second, finrank_euclideanSpace_fin]
  change (∫ z, ‖signal z‖^2 ∂seeds n p u) / n = p
  rw [he, mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')]

/-- Exchange the two middle factors to group the undisclosed components
and the known components separately. -/
private theorem regroup (α β γ δ : Measure (Space n))
    [SFinite α] [SFinite β] [SFinite γ] [SFinite δ] :
    MeasurePreserving (fun z : Seed n × Seed n => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((α.prod β).prod (γ.prod δ)) ((α.prod γ).prod (β.prod δ)) := by
  have h : MeasurePreserving (fun z : Space n × Seed n => (z.2.1,z.1,z.2.2))
      (β.prod (γ.prod δ)) (γ.prod (β.prod δ)) :=
    (measurePreserving_prodAssoc γ β δ).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id δ)).comp
        ((measurePreserving_prodAssoc β γ δ).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc α γ (β.prod δ)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id α).prod h).comp (measurePreserving_prodAssoc α β (γ.prod δ)))

private def H (n : ℕ) (s : ℝ) :=
  entropy (stdGaussian (Space n)) (fun _ => (0 : Space n)) +
    (n : ℝ) / 2 * Real.log (1 + s)

/-- After the known term is removed, it suffices to check a product law
for the remaining signal and the labels. -/
private theorem known_shift {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure W} [IsProbabilityMeasure ν]
    {X Y : Ω → Space n} {L : Ω → W} {f : W → Space n}
    (hp : 0 ≤ p) (h : MeasurePreserving (fun z => (X z, L z)) μ ((normal n p).prod ν))
    (hf : Measurable f) (he : ∀ z, Y z = X z + f (L z)) :
    entropyGiven μ L Y = H n p := by
  have hx : MeasurePreserving X μ (normal n p) := measurePreserving_fst.comp h
  have hl : MeasurePreserving L μ ν := measurePreserving_snd.comp h
  have hi := (indepFun_iff_hasLaw_prodMk_prod hx.hasLaw hl.hasLaw).mpr h.hasLaw
  rw [funext he, GaussianChannel.entropyGiven_gaussian_add hl.measurable hx.measurable
    hi hp hx.map_eq hf, H, finrank_euclideanSpace_fin]

/-- Conditioning on a common vector replaces its total signal power by
its private power in the output variance. -/
private theorem output_eq (n : ℕ) (a : ℝ) (hu : 0 ≤ u) (hp : u ≤ p)
    (hv : 0 ≤ v) (hq : v ≤ q) (i j : Bool) :
    output a (input n hu hp) (input n hv hq) i j =
      H n ((if i then u else p) + a^2 * (if j then v else q)) := by
  let μ := (seeds n p u).prod (seeds n q v)
  let Y := fun z : Seed n × Seed n => signal z.1 + a • signal z.2
  have hx := signal_law (n := n) hu hp
  have hy := signal_law (n := n) hv hq
  have hp' := hu.trans hp
  have hq' := hv.trans hq
  cases i <;> cases j
  · change entropyGiven μ (fun _ => ()) Y = H n (p + a^2*q)
    have h : MeasurePreserving Y μ (normal n (p + a^2*q)) :=
      (mix_law a hp' hq').comp (hx.prod hy)
    rw [GaussianChannel.entropyGiven_gaussian measurable_const h.measurable
      (indepFun_const_right Y ()) (add_nonneg hp' (mul_nonneg (sq_nonneg a) hq')) h.map_eq,
      H, finrank_euclideanSpace_fin]
  · change entropyGiven μ (fun z => z.2.1) Y = H n (p + a^2*v)
    have h : MeasurePreserving (fun z : Seed n × Seed n => ((signal z.1,z.2.2),z.2.1))
        μ (((normal n p).prod (normal n v)).prod (normal n (q-v))) :=
      ((measurePreserving_prodAssoc (normal n p) (normal n v) (normal n (q-v))).symm
        MeasurableEquiv.prodAssoc).comp (hx.prod Measure.measurePreserving_swap)
    have hh : MeasurePreserving (fun z : Seed n × Seed n => (signal z.1 + a • z.2.2,z.2.1))
        μ ((normal n (p + a^2*v)).prod (normal n (q-v))) :=
      ((mix_law a hp' hv).prod (MeasurePreserving.id _)).comp h
    refine known_shift (add_nonneg hp' (mul_nonneg (sq_nonneg a) hv)) hh
      (f := fun z => a • z) (by fun_prop) ?_
    intro z
    simp only [Y, signal, smul_add]
    abel
  · change entropyGiven μ (fun z => z.1.1) Y = H n (u + a^2*q)
    have h : MeasurePreserving (fun z : Seed n × Seed n => ((z.1.2,signal z.2),z.1.1))
        μ (((normal n u).prod (normal n q)).prod (normal n (p-u))) :=
      Measure.measurePreserving_swap.comp
        ((measurePreserving_prodAssoc (normal n (p-u)) (normal n u) (normal n q)).comp
          ((MeasurePreserving.id (seeds n p u)).prod hy))
    have hh : MeasurePreserving (fun z : Seed n × Seed n => (z.1.2 + a • signal z.2,z.1.1))
        μ ((normal n (u + a^2*q)).prod (normal n (p-u))) :=
      ((mix_law a hu hq').prod (MeasurePreserving.id _)).comp h
    refine known_shift (add_nonneg hu (mul_nonneg (sq_nonneg a) hq')) hh measurable_id ?_
    intro z
    simp only [Y, signal, id_eq]
    abel
  · change entropyGiven μ (fun z => (z.1.1,z.2.1)) Y = H n (u + a^2*v)
    have h : MeasurePreserving (fun z : Seed n × Seed n => ((z.1.2,z.2.2),(z.1.1,z.2.1)))
        μ (((normal n u).prod (normal n v)).prod
          ((normal n (p-u)).prod (normal n (q-v)))) :=
      Measure.measurePreserving_swap.comp
        (regroup (normal n (p-u)) (normal n u) (normal n (q-v)) (normal n v))
    have hh : MeasurePreserving (fun z : Seed n × Seed n => (z.1.2 + a • z.2.2,(z.1.1,z.2.1)))
        μ ((normal n (u + a^2*v)).prod ((normal n (p-u)).prod (normal n (q-v)))) :=
      ((mix_law a hu hv).prod (MeasurePreserving.id _)).comp h
    refine known_shift (add_nonneg hu (mul_nonneg (sq_nonneg a) hv)) hh
      (f := mix a) (measurable_fst.add (measurable_snd.const_smul a)) ?_
    intro z
    simp only [Y, signal, mix, smul_add]
    abel

private theorem residual_eq (a : ℝ) (x : Input n) (hv : 0 ≤ v) (hq : v ≤ q) :
    residual a x (input n hv hq) = H n (a^2*v) := by
  let μ := x.μ.prod (seeds n q v)
  have h : MeasurePreserving (fun z : x.Ω × Seed n => (z.2.2,z.2.1))
      μ ((normal n v).prod (normal n (q-v))) :=
    Measure.measurePreserving_swap.comp measurePreserving_snd
  have hh : MeasurePreserving (fun z : x.Ω × Seed n => (a • z.2.2,z.2.1))
      μ ((normal n (a^2*v)).prod (normal n (q-v))) :=
    ((scale a hv).prod (MeasurePreserving.id _)).comp h
  change entropyGiven μ (fun z => z.2.1) (fun z => a • signal z.2) = _
  refine known_shift (mul_nonneg (sq_nonneg a) hv) hh (f := fun z => a • z) (by fun_prop) ?_
  intro z
  rw [signal, smul_add, add_comm]

theorem row_eq (hn : 0 < n) (ha : a^2 = g) (hu : 0 ≤ u) (hp : u ≤ p)
    (hv : 0 ≤ v) (hq : v ≤ q) (i j : Bool) :
    row a (input n hu hp) (input n hv hq) i j =
      GaussianRows.f g (if i then u else p) (if j then v else q) - GaussianRows.f g 0 v := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [row, output_eq, residual_eq, H, H, GaussianRows.f, GaussianRows.f, ha, add_zero,
    ← add_assoc]
  field_simp
  ring

/-- Both signed cross gains give the same row formulas when their squares
are equal. The inputs have exactly the requested powers. -/
theorem realize (hn : 0 < n) (ha : a^2 = g) (hb : b^2 = g)
    (hu : 0 ≤ u) (hp : u ≤ p) (hv : 0 ≤ v) (hq : v ≤ q) :
    ∃ x y : Input n, rows a b x y = GaussianRows.rows g p q u v ∧
      x.power = p ∧ y.power = q := by
  refine ⟨input n hu hp, input n hv hq, ?_, power hn hu hp, power hn hv hq⟩
  simp only [rows, GaussianRows.rows, row_eq hn ha hu hp hv hq, row_eq hn hb hv hq hu hp,
    Bool.false_eq_true, ↓reduceIte]

theorem base (ha : a^2 = g) (hb : b^2 = g) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    ∃ x y : Input 1, x.power = p ∧ y.power = q ∧ rows a b x y = GaussianRows.base g p q := by
  obtain ⟨x, y, hr, hx, hy⟩ := realize Nat.one_pos ha hb hp.le le_rfl le_rfl hq.le
  exact ⟨x, y, hx, hy, hr⟩

theorem rev (ha : a^2 = g) (hb : b^2 = g) (hg : g < 1)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    ∃ x y : Input 1, x.power = p ∧ y.power = q ∧ rows a b x y = GaussianRows.rev g p q := by
  have hg' := (sq_nonneg a).trans_eq ha
  obtain ⟨x, y, hr, hx, hy⟩ := realize Nat.one_pos ha hb le_rfl hp.le
    (mul_nonneg hg' hq.le) (mul_le_of_le_one_left hq.le hg.le)
  exact ⟨x, y, hx, hy, hr⟩

end Letters.Channel.GaussianInputs

