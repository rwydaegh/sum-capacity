import Letters.SenderRegression

/-! A change of sign of the whole alphabet reflects both the observation
and the score. The projected second moment is unchanged. -/

noncomputable section

namespace Letters.Sender

open MeasureTheory ProbabilityTheory Entropy Channel
open scoped RealInnerProductSpace

variable {n : ℕ} (u : Sender n)

private theorem score_reflect {ι : Type} [Fintype ι] (q : Law ι) (x : ι → Space n)
    (y : Space n) :
    ShiftLaw.score q (fun i => -x i) (-y) = -ShiftLaw.score q x y := by
  have he (i : ι) : -y - -x i = -(y - x i) := by abel
  simp only [ShiftLaw.score, Score.negScore, Score.posterior, Score.component, Score.density,
    he, norm_neg, smul_neg, Finset.sum_neg_distrib]

theorem f_mul_neg (b t : ℝ) (i : u.W × u.I) (z : Space n) :
    (u.mul (-b)).f t i (-z) = -(u.mul b).f t i z := by
  have he : ShiftLaw.units (Real.sqrt t) (u.mul (-b)).X =
      fun j => -ShiftLaw.units (Real.sqrt t) (u.mul b).X j := by
    funext j
    change (Real.sqrt t)⁻¹ • ((-b) • u.X j) = -((Real.sqrt t)⁻¹ • (b • u.X j))
    rw [neg_smul, smul_neg]
  have ho : ((u.mul (-b)).obs t i (-z)).2 = -((u.mul b).obs t i z).2 := by
    simp only [obs, mul, Pi.smul_apply, neg_smul, smul_neg, neg_add]
  unfold f score
  rw [he, ho, smul_neg]
  have h := score_reflect (u.q i.1) (ShiftLaw.units (Real.sqrt t) (u.mul b).X)
    ((Real.sqrt t)⁻¹ • ((u.mul b).obs t i z).2)
  exact (congrArg ((Real.sqrt t)⁻¹ • ·) h).trans (smul_neg _ _)

private theorem reflect_law :
    MeasurePreserving (fun p : (u.W × u.I) × Space n => (p.1, -p.2)) u.law u.law := by
  have h : MeasurePreserving (fun z : Space n => -z)
      (stdGaussian (Space n)) (stdGaussian (Space n)) :=
    ⟨measurable_id.neg, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  exact (MeasurePreserving.id u.joint.dist).prod h

theorem projected_mul_neg (b t : ℝ) (v : Space n) :
    (u.mul (-b)).projected t v = (u.mul b).projected t v := by
  let G := fun p : (u.W × u.I) × Space n => ⟪v, (u.mul (-b)).f t p.1 p.2⟫ ^ 2
  have hm : Measurable G :=
    ((innerSL ℝ v).continuous.measurable.comp ((u.mul (-b)).measurable_f t)).pow_const 2
  have h := integral_map (μ := u.law) u.reflect_law.measurable.aemeasurable hm.aestronglyMeasurable
  rw [u.reflect_law.map_eq] at h
  change (∫ p, G p ∂u.law) = ∫ p, ⟪v, (u.mul b).f t p.1 p.2⟫ ^ 2 ∂u.law
  rw [h]
  simp only [G, f_mul_neg, inner_neg_right, neg_sq]

/-- At every positive variance the projected Fisher information depends
on a scalar gain only through its square. -/
theorem projected_mul_eq {a b t : ℝ} (hab : a ^ 2 = b ^ 2) (_ht : 0 < t) (v : Space n) :
    (u.mul a).projected t v = (u.mul b).projected t v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab with rfl | rfl
  · rfl
  · exact u.projected_mul_neg b t v

end Letters.Sender
