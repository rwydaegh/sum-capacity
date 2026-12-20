import Six.Basic
import Six.FineContinuation

/-! Information lost about a label, in doubled nats. The constants are
independent of the alphabet, the number of coordinates, and the input law. -/
noncomputable section

namespace Six.FineInformation

open Set Real

variable {b D m : ℝ → ℝ} {a q r δ ξ t h C B M : ℝ}

/-- The score after removing the prediction from the unlabelled reading
has squared length B. The residual score has squared length R. -/
structure ScoreStep (t B R v : ℝ) : Prop where
  B_nonneg : 0 ≤ B
  R_nonneg : 0 ≤ R
  prediction : v ≤ 2 * (1+t)^2 * (B+R)
  reverse : t^2 * B ≤ 2*v + 2*t^2*R

/-- A score vector, a rescaled prediction error and their residual.
One may take the vector space here to be the space of square integrable
fields. A diagonal reference with eigenvalues in [t,1+t] gives the two
norm inequalities. -/
theorem scoreStep {E : Type*} [NormedAddCommGroup E]
    {X Y : E} {v R : ℝ}
    (hY : t^2 * ‖Y‖^2 ≤ v) (hY' : v ≤ (1+t)^2 * ‖Y‖^2)
    (hR : ‖X-Y‖^2 ≤ R) : ScoreStep t (‖X‖^2) R v := by
  have h₁ : ‖Y‖^2 ≤ 2 * (‖X‖^2 + R) := by
    have hu := norm_sub_le X (X-Y)
    rw [sub_sub_cancel] at hu
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2, hR, sq_nonneg (‖X‖ - ‖X-Y‖)]
  have h₂ : ‖X‖^2 ≤ 2 * (‖Y‖^2 + R) := by
    have hu := norm_add_le (X-Y) Y
    rw [sub_add_cancel] at hu
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2, hR, sq_nonneg (‖Y‖ - ‖X-Y‖)]
  refine ⟨sq_nonneg _, (sq_nonneg _).trans hR, hY'.trans ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans_eq (by ring)
  · linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg t), hY]

/-- The nonnegative divergence and prediction error accompany the two
de Bruijn identities at each positive noise variance. -/
structure Profile (b D m : ℝ → ℝ) : Prop where
  D_nonneg : ∀ t, 0 < t → 0 ≤ D t
  m_nonneg : ∀ t, 0 < t → 0 ≤ m t
  m_mono : MonotoneOn m (Ioi 0)
  heat : ∀ t, 0 < t → ∃ B R, HasDerivAt b (-B) t ∧ HasDerivAt D (-R) t ∧
    ScoreStep t B R (m t)

theorem Profile.b_anti (hp : Profile b D m) : AntitoneOn b (Ioi 0) := by
  have hd (t) (ht : t ∈ Ioi (0 : ℝ)) : DifferentiableAt ℝ b t ∧ deriv b t ≤ 0 := by
    obtain ⟨B, R, hb, _, hs⟩ := hp.heat t ht
    exact ⟨hb.differentiableAt, hb.deriv.trans_le (neg_nonpos.mpr hs.B_nonneg)⟩
  exact antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hd t (interior_subset ht)).2)

theorem Profile.D_anti (hp : Profile b D m) : AntitoneOn D (Ioi 0) := by
  have hd (t) (ht : t ∈ Ioi (0 : ℝ)) : DifferentiableAt ℝ D t ∧ deriv D t ≤ 0 := by
    obtain ⟨B, R, _, hD, hs⟩ := hp.heat t ht
    exact ⟨hD.differentiableAt, hD.deriv.trans_le (neg_nonpos.mpr hs.R_nonneg)⟩
  exact antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hd t (interior_subset ht)).2)

private theorem comparison {F : ℝ → ℝ} {u v c : ℝ} (huv : u ≤ v)
    (hF : ∀ t ∈ Icc u v, ∃ d, HasDerivAt F d t ∧ d ≤ c) :
    F v - F u ≤ c * (v-u) := by
  have hd (t) (ht : t ∈ Icc u v) : DifferentiableAt ℝ F t ∧ deriv F t ≤ c := by
    obtain ⟨d, hder, hdc⟩ := hF t ht
    exact ⟨hder.differentiableAt, hder.deriv.trans_le hdc⟩
  exact (convex_Icc u v).image_sub_le_mul_sub_of_deriv_le
    (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hd t (interior_subset ht)).2)
    u (left_mem_Icc.mpr huv) v (right_mem_Icc.mpr huv) huv

def predictK (ξ : ℝ) : ℝ := 18 / ξ

def shortK (r ξ : ℝ) : ℝ := 2 * predictK ξ / r^2 + 2

def lossK (r δ ξ : ℝ) : ℝ :=
  shortK r ξ + (shortK r ξ + 2/r + (2+δ) * predictK ξ / r)/δ

theorem predictK_pos (hξ : 0 < ξ) : 0 < predictK ξ := by
  unfold predictK
  positivity

theorem shortK_pos (hr : 0 < r) (hξ : 0 < ξ) : 0 < shortK r ξ := by
  unfold shortK predictK
  positivity

theorem lossK_pos (hr : 0 < r) (hd : 0 < δ) (hξ : 0 < ξ) : 0 < lossK r δ ξ := by
  unfold lossK shortK predictK
  positivity

/-- Compare the two entropies on the short interval starting at unit noise. -/
theorem prediction (hp : Profile b D m) (hξ : 0 < ξ) (hξ' : ξ < 1) :
    m 1 ≤ predictK ξ * (b 1 - b (1+ξ) + D 1) := by
  have h := comparison (F := fun u => 18 * (b u + D u)) (c := -m 1)
      (show 1 ≤ 1 + ξ by linarith) (by
    intro t ht
    have ht0 := zero_lt_one.trans_le ht.1
    obtain ⟨B, R, hb, hD, hs⟩ := hp.heat t ht0
    refine ⟨_, (hb.add hD).const_mul 18, ?_⟩
    have hm := hp.m_mono (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr ht0) ht.1
    have ht' : 2 * (1+t)^2 ≤ 18 := by
      have hh := pow_le_pow_left₀ (show 0 ≤ 1+t by positivity)
        (show 1+t ≤ 3 by linarith [ht.2]) 2
      linarith only [hh]
    have hbr := mul_le_mul_of_nonneg_right ht' (add_nonneg hs.B_nonneg hs.R_nonneg)
    linarith only [hm, hs.prediction, hbr])
  rw [predictK, div_mul_eq_mul_div, le_div_iff₀ hξ]
  linarith only [h, hp.D_nonneg (1+ξ) (by positivity)]

/-- Use the reverse estimate on the earlier interval. -/
theorem early (hp : Profile b D m) (hr : 0 < r) (hr' : r ≤ 1) :
    b r - b 1 ≤ 2 * m 1 / r^2 + 2 * D r := by
  have hm0 := hp.m_nonneg 1 zero_lt_one
  have bound : ∀ t ∈ Icc r 1, ∃ d, HasDerivAt (fun v => -b v + 2*D v) d t ∧
      d ≤ 2*m 1/r^2 := by
    intro t ht
    have ht0 := hr.trans_le ht.1
    obtain ⟨B, R, hb, hD, hs⟩ := hp.heat t ht0
    refine ⟨_, hb.neg.add (hD.const_mul 2), ?_⟩
    have hm := hp.m_mono (mem_Ioi.mpr ht0) (mem_Ioi.mpr zero_lt_one) ht.2
    have hbr : t^2 * (B-2*R) ≤ 2 * m 1 := by linarith only [hm, hs.reverse]
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    have hle : r^2 * (B-2*R) ≤ 2*m 1 := by
      rcases le_total 0 (B-2*R) with hpos|hneg
      · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le ht.1 2) hpos).trans hbr
      · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg).trans (by positivity)
    linarith only [hle]
  have h := comparison hr' bound
  have hv : 0 ≤ 2 * m 1 / r^2 := by positivity
  linarith only [h, mul_nonneg hv hr.le, hp.D_nonneg 1 zero_lt_one]

theorem prediction_at (hp : Profile b D m) (hr : 0 < r) (hr' : r ≤ 1)
    (hξ : 0 < ξ) (hξ' : ξ < 1) :
    m 1 ≤ predictK ξ * (b 1 - b (1+ξ) + D r) :=
  (prediction hp hξ hξ').trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (hp.D_anti (mem_Ioi.mpr hr) (mem_Ioi.mpr zero_lt_one) hr') _)
    (predictK_pos hξ).le)

theorem short (hp : Profile b D m) (hr : 0 < r) (hr' : r ≤ 1)
    (hξ : 0 < ξ) (hξ' : ξ < 1) :
    b r - b 1 ≤ shortK r ξ * (b 1 - b (1+ξ) + D r) := by
  have hm := prediction_at hp hr hr' hξ hξ'
  have hj := hp.b_anti (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (by positivity : 0 < 1+ξ))
    (show (1:ℝ) ≤ 1+ξ by linarith)
  refine (early hp hr hr').trans ?_
  unfold shortK
  rw [add_mul, div_mul_eq_mul_div, mul_assoc]
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by norm_num)) (sq_nonneg _)) (by linarith)

theorem later (hp : Profile b D m)
    (hc : Continuation (b (1+ξ)) M ξ ((q+(1+ξ))*D (1+ξ)))
    (hr : 0 < r) (hr' : r < 1/8) (hξ : 0 < ξ) (hξ' : ξ < 1) (hq : q ≤ ξ) :
    M ≤ b (1+ξ) + 4/ξ * D r := by
  refine (mean hc hξ).trans (add_le_add_right ?_ _)
  rw [div_mul_eq_mul_div]
  have hξ0 : 0 < 1+ξ := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul (by linarith)
    (hp.D_anti (mem_Ioi.mpr hr) (mem_Ioi.mpr hξ0) (by linarith))
    (hp.D_nonneg _ hξ0) (by norm_num)) hξ.le

/-- The extra observation W has input and output information u,v, and
information i about its source label. The first two bounds concern the
conditional information given respectively V and its noisy reading. -/
def Competition (b D m : ℝ → ℝ) (a q r δ : ℝ) : Prop :=
  ∃ i u v : ℝ, i - u ≤ m 1/r ∧ u - v ≤ m 1/r ∧
    (1+δ)*v - δ*u ≤ (1+δ)*b r - δ*a ∧
    Continuation i (b (2*r)) r ((q+r) * D r)

theorem competition_bound (hp : Profile b D m) (hc : Competition b D m a q r δ)
    (hr : 0 < r) (hr' : r < 1/8) (hd : 0 < δ) (hq : q ≤ 1) :
    δ * (a - b r) ≤ b r - b 1 + 2/r * D r + (2+δ) * m 1 / r := by
  obtain ⟨i,u,v,hu,hv,ho,hc⟩ := hc
  have hbi := (hp.b_anti (mem_Ioi.mpr (by positivity : 0 < 2*r))
    (mem_Ioi.mpr zero_lt_one) (by linarith)).trans (mean hc hr)
  have hc' : (q+r)*D r/r ≤ 2/r * D r := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (hp.D_nonneg _ hr)) hr.le
  rw [mul_div_assoc]
  linarith only [hu, mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+δ by positivity), ho, hbi, hc']

theorem loss (hp : Profile b D m) (hc : Competition b D m a q r δ)
    (hr : 0 < r) (hr' : r < 1/8) (hd : 0 < δ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hq : q ≤ 1) : a - b 1 ≤ lossK r δ ξ * (b 1 - b (1+ξ) + D r) := by
  have hr1 : r ≤ 1 := by linarith
  have hm := prediction_at hp hr hr1 hξ hξ'
  have hl := short hp hr hr1 hξ hξ'
  have hj := hp.b_anti (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (by positivity : 0 < 1+ξ))
    (show (1:ℝ) ≤ 1+ξ by linarith)
  rw [lossK, add_mul, div_mul_eq_mul_div, show a - b 1 = b r - b 1 + (a - b r) by ring]
  refine add_le_add hl ((le_div_iff₀ hd).mpr ?_)
  rw [mul_comm (a-b r), add_mul, add_mul]
  refine (competition_bound hp hc hr hr' hd hq).trans (add_le_add (add_le_add hl ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hr.le

end Six.FineInformation
