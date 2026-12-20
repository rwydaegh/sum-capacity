import Letters.Channel

/-! Removing the two input means in a single public state. Each receiver
sees a fixed translation, for all four choices of known labels. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory Smoothed

variable {n : ℕ}

theorem Input.memLp_two (x : Input n) : MemLp x.X 2 x.μ :=
  (memLp_two_iff_integrable_sq_norm x.measurable_X.aestronglyMeasurable).mpr x.energy

def Input.mean (x : Input n) : Space n := ∫ ω, x.X ω ∂x.μ

/-- Keep the sample space, law and label, and subtract the unconditional
mean of the input in this state. -/
def Input.centered (x : Input n) : Input n :=
  { x with
    X := fun ω => x.X ω - x.mean
    measurable_X := x.measurable_X.sub measurable_const
    energy := by
      have h := x.memLp_two.sub (memLp_const x.mean)
      exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h }

theorem Input.centered_mean (x : Input n) : (∫ ω, x.centered.X ω ∂x.centered.μ) = 0 := by
  change (∫ ω, x.X ω - x.mean ∂x.μ) = 0
  rw [integral_sub (x.memLp_two.integrable (by norm_num)) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  exact sub_self _

theorem Input.centered_power (x : Input n) :
    x.centered.power = x.power - ‖x.mean‖ ^ 2 / n := by
  unfold power
  rw [← sub_div]
  exact congrArg (· / (n : ℝ)) (Quantize.centered_power x.memLp_two)

theorem Input.centered_power_le (x : Input n) : x.centered.power ≤ x.power := by
  rw [x.centered_power]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem Input.centered_finite (x : Input n) (hx : (Set.range x.X).Finite) :
    (Set.range x.centered.X).Finite :=
  (hx.image (fun z => z - x.mean)).subset fun _ ⟨ω, h⟩ => ⟨x.X ω, ⟨ω, rfl⟩, h⟩

theorem Input.centered_label (x : Input n) : x.centered.label = x.label := rfl

theorem Input.centered_label_finite (x : Input n) (hx : (Set.range x.label).Finite) :
    (Set.range x.centered.label).Finite := hx

theorem output_centered (a : ℝ) (x y : Input n) (u v : Bool) :
    output a x.centered y.centered u v = output a x y u v := by
  have h {W : Type} [MeasurableSpace W] {L : x.Ω × y.Ω → W} (hl : Measurable L) :
      entropyGiven (x.μ.prod y.μ) L
        (fun w => (x.X w.1 - x.mean) + a • (y.X w.2 - y.mean)) =
      entropyGiven (x.μ.prod y.μ) L (fun w => x.X w.1 + a • y.X w.2) := by
    simp_rw [smul_sub, sub_add_sub_comm, sub_eq_add_neg]
    have hm : Measurable (fun w : x.Ω × y.Ω => x.X w.1 + a • y.X w.2) :=
      (x.measurable_X.comp measurable_fst).add ((y.measurable_X.comp measurable_snd).const_smul a)
    exact entropyGiven_translate (μ := x.μ.prod y.μ) (f := fun _ : W => -(x.mean + a • y.mean))
      hl hm measurable_const
  have hL : Measurable (fun w : x.Ω × y.Ω => x.label w.1) :=
    x.measurable_label.comp measurable_fst
  have hR : Measurable (fun w : x.Ω × y.Ω => y.label w.2) :=
    y.measurable_label.comp measurable_snd
  cases u <;> cases v
  · exact h (measurable_const (a := ()))
  · exact h hR
  · exact h hL
  · exact h (hL.prodMk hR)

theorem residual_centered (a : ℝ) (x y : Input n) :
    residual a x.centered y.centered = residual a x y := by
  change entropyGiven (x.μ.prod y.μ) (fun w => y.label w.2)
    (fun w => a • (y.X w.2 - y.mean)) = _
  simp_rw [smul_sub, sub_eq_add_neg]
  have hl : Measurable (fun w : x.Ω × y.Ω => y.label w.2) := y.measurable_label.comp measurable_snd
  have hm : Measurable (fun w : x.Ω × y.Ω => a • y.X w.2) :=
    (y.measurable_X.comp measurable_snd).const_smul a
  exact entropyGiven_translate (μ := x.μ.prod y.μ) (f := fun _ : y.W => -(a • y.mean))
    hl hm measurable_const

theorem row_centered (a : ℝ) (x y : Input n) (u v : Bool) :
    row a x.centered y.centered u v = row a x y u v := by
  rw [row, output_centered, residual_centered, row]

theorem rows_centered (a b : ℝ) (x y : Input n) :
    rows a b x.centered y.centered = rows a b x y := by
  simp only [rows, row_centered]

/-- A price bound with nonnegative slopes needs testing only at zero
means. No power budget is imposed on the individual state. -/
theorem affine_of_centered_finite {a b g η Q C p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ x y : Input n, (Set.range x.X).Finite → (Set.range y.X).Finite →
      (Set.range x.label).Finite → (Set.range y.label).Finite →
      (∫ ω, x.X ω ∂x.μ) = 0 → (∫ ω, y.X ω ∂y.μ) = 0 →
      Price.F g η Q (rows a b x y).S (rows a b x y).T (rows a b x y).D ≤
        C + p * x.power + q * y.power)
    (x y : Input n) (hx : (Set.range x.X).Finite) (hy : (Set.range y.X).Finite)
    (hl : (Set.range x.label).Finite) (hr : (Set.range y.label).Finite) :
    Price.F g η Q (rows a b x y).S (rows a b x y).T (rows a b x y).D ≤
      C + p * x.power + q * y.power := by
  have hc := h x.centered y.centered (x.centered_finite hx) (y.centered_finite hy)
    (x.centered_label_finite hl) (y.centered_label_finite hr) x.centered_mean y.centered_mean
  rw [rows_centered] at hc
  exact hc.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left x.centered_power_le hp))
    (mul_le_mul_of_nonneg_left y.centered_power_le hq))

end Letters.Channel
