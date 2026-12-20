import Letters.BoostEntropy
import Letters.BoostRows
import Letters.CenterChannel
import Letters.GaussianInputs
import Letters.JoinInput

/-! Superimpose new common Gaussian signals on an arbitrary channel
letter. Each new common label retains the old label and reveals the
new Gaussian vector. The input means are removed before superposition. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory Smoothed Concatenation
open GaussianInputs (normal normal_energy mix mix_law scale)
open scoped RealInnerProductSpace

variable {n : ℕ} {a b g p q P Q : ℝ}

section Energy

variable {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → Space n} {Y : Θ → Space n}

private theorem sum_energy (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun w => ‖X w‖ ^ 2) μ) (hj : Integrable (fun w => ‖Y w‖ ^ 2) ν) :
    Integrable (fun w => ‖X w.1 + Y w.2‖ ^ 2) (μ.prod ν) := by
  have hx := (memLp_two_iff_integrable_sq_norm
    (hX.comp measurable_fst).aestronglyMeasurable).mpr (hi.comp_fst ν)
  have hy := (memLp_two_iff_integrable_sq_norm
    (hY.comp measurable_snd).aestronglyMeasurable).mpr (hj.comp_snd μ)
  exact (memLp_two_iff_integrable_sq_norm
    ((hX.comp measurable_fst).add (hY.comp measurable_snd)).aestronglyMeasurable).mp (hx.add hy)

private theorem centered_add (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun w => ‖X w‖ ^ 2) μ) (hj : Integrable (fun w => ‖Y w‖ ^ 2) ν)
    (hz : (∫ t, Y t ∂ν) = 0) :
    (∫ w, ‖X w.1 + Y w.2‖ ^ 2 ∂μ.prod ν) =
      (∫ s, ‖X s‖ ^ 2 ∂μ) + (∫ t, ‖Y t‖ ^ 2 ∂ν) := by
  have hx := ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  have hy := ((memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr hj).integrable
    (by norm_num)
  have hc : Integrable (fun w => ⟪X w.1, Y w.2⟫) (μ.prod ν) :=
    hx.op_fst_snd (by fun_prop) ⟨1, fun x y => by
      simpa only [one_mul] using norm_inner_le_norm (𝕜 := ℝ) x y⟩ hy
  have he : (∫ w, ⟪X w.1, Y w.2⟫ ∂μ.prod ν) = ⟪∫ s, X s ∂μ, ∫ t, Y t ∂ν⟫ :=
    integral_prod_bilin (innerSL ℝ) hx hy
  simp_rw [norm_add_sq_real]
  rw [integral_add ((hi.comp_fst ν).fun_add (hc.const_mul 2)) (hj.comp_snd μ),
    integral_add (hi.comp_fst ν) (hc.const_mul 2), integral_const_mul, he, hz,
    inner_zero_right, mul_zero, add_zero, integral_fun_fst (fun s => ‖X s‖ ^ 2),
    integral_fun_snd (fun t => ‖Y t‖ ^ 2), probReal_univ, probReal_univ, one_smul, one_smul]

private theorem normal_moment (n : ℕ) (hp : 0 ≤ p) :
    (∫ z, ‖z‖ ^ 2 ∂normal n p) = p * (n : ℝ) := by
  have hm : Measurable (fun z : Space n => ‖z‖ ^ 2) := by fun_prop
  have hs : Measurable (fun z : Space n => Real.sqrt p • z) := by fun_prop
  rw [normal, integral_map hs.aemeasurable hm.aestronglyMeasurable]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hp]
  rw [integral_const_mul, MarkFisher.second, finrank_euclideanSpace_fin]

end Energy

/-- Adjoin a common Gaussian vector. The seed can be deterministic
when its power is zero. -/
def Input.overlay (x : Input n) (p : ℝ) : Input n where
  Ω := Space n × x.Ω
  μ := (normal n p).prod x.μ
  W := Space n × x.W
  label := Prod.map id x.label
  X := fun w => w.1 + x.X w.2
  measurable_label := measurable_id.prodMap x.measurable_label
  measurable_X := measurable_fst.add (x.measurable_X.comp measurable_snd)
  energy := sum_energy (X := fun z : Space n => z) (Y := x.X) measurable_id x.measurable_X (normal_energy n p) x.energy

/-- The state mean cannot carry information. Remove it before adding
the new common signal. -/
def Input.boost (x : Input n) (p : ℝ) : Input n := x.centered.overlay p

theorem Input.boost_power (x : Input n) (hn : 0 < n) (hp : 0 ≤ p) :
    (x.boost p).power = x.centered.power + p := by
  have he := centered_add measurable_id x.centered.measurable_X
    (normal_energy n p) x.centered.energy x.centered_mean
  simp only [id_eq, normal_moment n hp] at he
  change (∫ w, ‖w.1 + x.centered.X w.2‖ ^ 2 ∂(normal n p).prod x.centered.μ) /
    (n : ℝ) = (∫ w, ‖x.centered.X w‖ ^ 2 ∂x.centered.μ) / n + p
  rw [he, add_div, mul_div_cancel_right₀ _ (by positivity : (n : ℝ) ≠ 0), add_comm]

theorem Input.boost_power_le (x : Input n) (hn : 0 < n) (hp : 0 ≤ p) :
    (x.boost p).power ≤ x.power + p := by
  rw [x.boost_power hn hp]
  exact add_le_add_left x.centered_power_le _

namespace Overlay

section Known

variable {Ω Θ W : Type} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace W]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : Ω → W} {X : Ω → Space n} {f : Θ → Space n}

/-- A fresh Gaussian word that has been announced to the receiver is
only a known shift. Its law need not have a density. -/
private theorem known (hL : Measurable L) (hX : Measurable X) (hf : Measurable f) :
    entropyGiven (ν.prod μ) (Prod.map id L) (fun w => X w.2 + f w.1) =
      entropyGiven μ L X := by
  have ht := entropyGiven_translate (μ := ν.prod μ) (measurable_id.prodMap hL)
    (hX.comp measurable_snd) (hf.comp measurable_fst)
  exact ht.trans (entropyGiven_second ν μ measurable_id hL hX)

end Known

variable (a : ℝ) (x y : Input n) (p q : ℝ)

theorem residual_overlay :
    residual a (x.overlay p) (y.overlay q) = residual a x y := by
  rw [residual_eq, residual_eq]
  change entropyGiven ((normal n q).prod y.μ) (Prod.map id y.label)
    (fun w => a • (w.1 + y.X w.2)) = _
  have he (w : Space n × y.Ω) : a • (w.1 + y.X w.2) = a • y.X w.2 + a • w.1 := by
    rw [smul_add, add_comm]
  simp_rw [he]
  exact known (X := fun w => a • y.X w) (f := fun z => a • z)
    y.measurable_label (y.measurable_X.const_smul a) (by fun_prop)

/-- Once both labels are given, both superimposed signals disappear. -/
theorem both :
    output a (x.overlay p) (y.overlay q) true true = output a x y true true := by
  let μ := (x.overlay p).μ.prod (y.overlay q).μ
  let L := Prod.map (x.overlay p).label (y.overlay q).label
  let Y := signal a (x.overlay p) (y.overlay q)
  have hl : Measurable L := (x.overlay p).measurable_label.prodMap (y.overlay q).measurable_label
  have hy : Measurable Y := signal_measurable _ _ _
  have hi : Integrable (fun w => ‖Y w‖ ^ 2) μ := signal_energy _ _ _
  let M :
    (Space n × Space n) × x.Ω × y.Ω → (Space n × Space n) × x.W × y.W :=
    Prod.map id (Prod.map x.label y.label)
  let Z := fun w : (Space n × Space n) × x.Ω × y.Ω => signal a x y w.2 + mix a w.1
  have hm : Measurable M := measurable_id.prodMap (x.measurable_label.prodMap y.measurable_label)
  have hf : Measurable (mix (n := n) a) := measurable_fst.add (measurable_snd.const_smul a)
  have hz : Measurable Z := ((signal_measurable a x y).comp measurable_snd).add
    (hf.comp measurable_fst)
  have he : Y = Z ∘ regroup := by
    funext w
    change w.1.1 + x.X w.1.2 + a • (w.2.1 + y.X w.2.2) =
      x.X w.1.2 + a • y.X w.2.2 + (w.1.1 + a • w.2.1)
    rw [smul_add]
    abel
  change entropyGiven μ L Y = _
  rw [← relabel hl hy hi measurable_regroup measurable_regroup (fun _ => rfl), he]
  exact (transfer (regroup_law (normal n p) x.μ (normal n q) y.μ) hm hz).trans
    (known (x.measurable_label.prodMap y.measurable_label) (signal_measurable a x y) hf)


section Single

variable {Ω Γ W : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace W]
    {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ τ : Measure (Space n)} [IsProbabilityMeasure κ] [IsProbabilityMeasure τ]
    {T : Γ → Space n × Ω × Space n} {L : Ω → W} {X : Ω → Space n}
    {f h : Space n → Space n} {Y : Γ → Space n}

private theorem one_known (ht : MeasurePreserving T ν (κ.prod (μ.prod τ)))
    (hl : Measurable L) (hx : Measurable X) (hf : Measurable f) (hh : Measurable h)
    (he : ∀ w, Y w = X (T w).2.1 + h (T w).2.2 + f (T w).1) :
    entropyGiven ν (fun w => ((T w).1, L (T w).2.1)) Y =
    entropyGiven (μ.prod τ) (fun w => L w.1) (fun w => X w.1 + h w.2) := by
  let Z := fun w : Ω × Space n => X w.1 + h w.2
  have hz : Measurable Z := (hx.comp measurable_fst).add (hh.comp measurable_snd)
  have he' : Y = (fun w : Space n × Ω × Space n => Z w.2 + f w.1) ∘ T := funext he
  rw [he']
  exact (transfer ht (measurable_id.prodMap (hl.comp measurable_fst))
    ((hz.comp measurable_snd).add (hf.comp measurable_fst))).trans (known (hl.comp measurable_fst) hz hf)

private theorem extract (κ τ : Measure (Space n)) (μ : Measure Ω)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure τ] [IsProbabilityMeasure μ] :
    MeasurePreserving (fun w => (w.1.1, w.2, w.1.2)) ((κ.prod τ).prod μ) (κ.prod (μ.prod τ)) :=
  ((MeasurePreserving.id κ).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc κ τ μ)

end Single

/-- Only the desired sender's new common word is hidden. -/
theorem right_known :
    output a (x.overlay p) (y.overlay q) false true =
      entropyGiven ((x.μ.prod y.μ).prod (normal n p)) (fun w => y.label w.1.2)
        (fun w => signal a x y w.1 + w.2) := by
  have ht := (extract (normal n q) (normal n p) (x.μ.prod y.μ)).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id (x.μ.prod y.μ))).comp
      (regroup_law (normal n p) x.μ (normal n q) y.μ))
  apply one_known (Y := fun w : (Space n × x.Ω) × Space n × y.Ω =>
      w.1.1 + x.X w.1.2 + a • (w.2.1 + y.X w.2.2))
    (h := id) (f := fun z => a • z) ht (y.measurable_label.comp measurable_snd)
    (signal_measurable a x y) (by fun_prop) measurable_id
  intro w
  change w.1.1 + x.X w.1.2 + a • (w.2.1 + y.X w.2.2) =
    x.X w.1.2 + a • y.X w.2.2 + w.1.1 + a • w.2.1
  rw [smul_add]
  abel

/-- Only the interfering sender's new common word is hidden. -/
theorem left_known :
    output a (x.overlay p) (y.overlay q) true false =
      entropyGiven ((x.μ.prod y.μ).prod (normal n q)) (fun w => x.label w.1.1)
        (fun w => signal a x y w.1 + a • w.2) := by
  have ht := (extract (normal n p) (normal n q) (x.μ.prod y.μ)).comp
    (regroup_law (normal n p) x.μ (normal n q) y.μ)
  apply one_known (Y := fun w : (Space n × x.Ω) × Space n × y.Ω =>
      w.1.1 + x.X w.1.2 + a • (w.2.1 + y.X w.2.2))
    (h := fun z => a • z) (f := id) ht (x.measurable_label.comp measurable_fst)
    (signal_measurable a x y) measurable_id (by fun_prop)
  intro w
  change w.1.1 + x.X w.1.2 + a • (w.2.1 + y.X w.2.2) =
    x.X w.1.2 + a • y.X w.2.2 + a • w.2.1 + w.1.1
  rw [smul_add]
  abel

private theorem preserve_const {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : Ω → Θ} {X : Ω → Space n} {Y : Θ → Space n}
    (ht : MeasurePreserving T μ ν) (hy : Measurable Y) (he : ∀ w, X w = Y (T w)) :
    entropyGiven μ (fun _ => ()) X = entropyGiven ν (fun _ => ()) Y := by
  rw [show X = Y ∘ T from funext he]
  have hh := Concatenation.transfer (L := fun _ : Θ => ()) ht measurable_const hy
  simp only [Function.comp_def] at hh
  exact hh

/-- With no labels known the receiver sees both common signals. -/
theorem neither :
    output a (x.overlay p) (y.overlay q) false false =
      entropyGiven ((x.μ.prod y.μ).prod ((normal n p).prod (normal n q))) (fun _ => ())
        (fun w => signal a x y w.1 + mix a w.2) := by
  have ht := Measure.measurePreserving_swap.comp
    (regroup_law (normal n p) x.μ (normal n q) y.μ)
  let Y := fun w : (x.Ω × y.Ω) × Space n × Space n => signal a x y w.1 + mix a w.2
  have hf : Measurable (mix (n := n) a) := measurable_fst.add (measurable_snd.const_smul a)
  have hm : Measurable Y := ((signal_measurable a x y).comp measurable_fst).add
    (hf.comp measurable_snd)
  let X := fun w : (Space n × x.Ω) × Space n × y.Ω =>
    w.1.1 + x.X w.1.2 + a • (w.2.1 + y.X w.2.2)
  apply preserve_const (X := X) ht hm
  intro w
  change w.1.1 + x.X w.1.2 + a • (w.2.1 + y.X w.2.2) =
    x.X w.1.2 + a • y.X w.2.2 + (w.1.1 + a • w.2.1)
  rw [smul_add]
  abel

end Overlay

namespace Overlay

variable (x y : Input n)

private theorem centered_budget (a : ℝ) :
    1 + (∫ w, ‖signal a x.centered y.centered w‖ ^ 2 ∂x.centered.μ.prod y.centered.μ) / n ≤
      1 + x.power + a ^ 2 * y.power := by
  let Z := fun t => a • y.centered.X t
  have hm : Measurable Z := y.centered.measurable_X.const_smul a
  have hi : Integrable (fun t => ‖Z t‖ ^ 2) y.centered.μ := by
    simp only [Z, norm_smul, mul_pow]
    exact y.centered.energy.const_mul _
  have hz : (∫ t, Z t ∂y.centered.μ) = 0 := by
    unfold Z
    rw [integral_smul, y.centered_mean, smul_zero]
  have he := centered_add x.centered.measurable_X hm x.centered.energy hi hz
  change (∫ w, ‖signal a x.centered y.centered w‖ ^ 2 ∂x.centered.μ.prod y.centered.μ) = _ at he
  rw [he, add_div]
  simp only [Z, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
  rw [mul_div_assoc, ← add_assoc]
  exact add_le_add (add_le_add_right x.centered_power_le _)
    (mul_le_mul_of_nonneg_left y.centered_power_le (sq_nonneg _))

private theorem normalize {u v w h : ℝ} (hn : 0 < n)
    (hh : u + (n : ℝ) / 2 * h ≤ v) :
    2 / (n : ℝ) * (u - w) + h ≤ 2 / (n : ℝ) * (v - w) := by
  have hn' : 0 < (n : ℝ) := by positivity
  field_simp
  linarith only [hh]

theorem private_row (a p q : ℝ) :
    row a (x.boost p) (y.boost q) true true = row a x y true true := by
  rw [Input.boost, Input.boost, row, both, residual_overlay, ← row_centered, row]

variable {B : ℝ}

theorem own (hn : 0 < n) (hp : 0 ≤ p) (q : ℝ)
    (hB : 1 + x.power + a ^ 2 * y.power ≤ B) :
    row a x y false true + Real.log (1 + p / B) ≤
      row a (x.boost p) (y.boost q) false true := by
  rw [← row_centered a x y, Input.boost, Input.boost, row, row, right_known, residual_overlay]
  apply normalize hn
  exact entropyGiven_boost (T := id) (ν := normal n p) hn
    (y.centered.measurable_label.comp measurable_snd)
    (signal_measurable a x.centered y.centered) (signal_energy _ _ _) measurable_id hp
    Measure.map_id ((centered_budget x y a).trans hB)

theorem other (hn : 0 < n) (p : ℝ) (hq : 0 ≤ q)
    (hB : 1 + x.power + a ^ 2 * y.power ≤ B) :
    row a x y true false + Real.log (1 + a ^ 2 * q / B) ≤
      row a (x.boost p) (y.boost q) true false := by
  rw [← row_centered a x y, Input.boost, Input.boost, row, row, left_known, residual_overlay]
  apply normalize hn
  exact entropyGiven_boost hn (x.centered.measurable_label.comp measurable_fst)
    (signal_measurable a x.centered y.centered) (signal_energy _ _ _)
    (scale a hq).measurable (mul_nonneg (sq_nonneg _) hq) (scale a hq).map_eq
    ((centered_budget x y a).trans hB)

theorem total (hn : 0 < n) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hB : 1 + x.power + a ^ 2 * y.power ≤ B) :
    row a x y false false + Real.log (1 + (p + a ^ 2 * q) / B) ≤
      row a (x.boost p) (y.boost q) false false := by
  rw [← row_centered a x y, Input.boost, Input.boost, row, row, neither, residual_overlay]
  apply normalize hn
  exact entropyGiven_boost hn (measurable_const (a := ()))
    (signal_measurable a x.centered y.centered) (signal_energy _ _ _)
    (mix_law a hp hq).measurable (add_nonneg hp (mul_nonneg (sq_nonneg _) hq))
    (mix_law a hp hq).map_eq ((centered_budget x y a).trans hB)

end Overlay

/-- Both common labels retain all old information. The private rows are
unchanged. The remaining six increases use the original power budgets in
their denominators, even when the centered inputs leave slack. -/
theorem boost_rows (x y : Input n) (hn : 0 < n)
    (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hP : x.power ≤ P) (hQ : y.power ≤ Q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Admission.Covers (rows a b (x.boost p) (y.boost q))
      (Boost.add (rows a b x y) (Boost.increment g P Q p q)) := by
  have hg : 0 ≤ g := ha ▸ sq_nonneg _
  have h₁ : 1 + x.power + a ^ 2 * y.power ≤ Sharp.B₁ g P Q := by
    rw [ha, Sharp.B₁]
    gcongr
  have h₂ : 1 + y.power + b ^ 2 * x.power ≤ Sharp.B₂ g P Q := by
    rw [hb, Sharp.B₂, add_right_comm]
    gcongr
  have hc := Overlay.other x y hn p hq h₁
  have hd := Overlay.total x y hn hp hq h₁
  have hc' := Overlay.other y x hn q hp h₂
  have hd' := Overlay.total y x hn hq hp h₂
  rw [ha] at hc hd
  rw [hb] at hc' hd'
  rw [add_comm q (g * p)] at hd'
  refine ⟨?_, Overlay.own x y hn hp q h₁, hc, hd, ?_, Overlay.own y x hn hq p h₂, hc', hd'⟩
  · exact (add_zero _).trans_le (Overlay.private_row x y a p q).ge
  · exact (add_zero _).trans_le (Overlay.private_row y x b q p).ge

end Letters.Channel

