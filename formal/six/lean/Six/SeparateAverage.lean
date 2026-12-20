import Six.SeparateBasic
import Six.PlanSlope

/-! A strict supporting line at an interior point of the fourth range
bounds every phase with powers on opposite sides of the threshold.
At fixed gain a uniform gap then follows from compactness. -/

noncomputable section

namespace Six.Separate

open Real Set
variable {g m q α w b₁ b₂ v₁ v₂ : ℝ}

private theorem secant (D : Plan g) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ c ∈ Ioo x y, D.slope c * (y-x) = D.rate y - D.rate x := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope D.rate D.slope hxy
    (fun z hz => (D.rate_deriv (hx.trans hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => D.rate_deriv (hx.trans hz.1.le))
  exact ⟨c, hc, (eq_div_iff (sub_pos.mpr hxy).ne').mp he⟩

private theorem slope_lt (D : Plan g) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : D.mS < y) : D.slope y < D.slope x := by
  refine lt_of_le_of_ne (D.slope_antitone hx (hx.trans hxy.le) hxy.le) fun he => ?_
  exact hy.not_ge ((D.slope_eq_iff hx hxy).mp he.symm).2

/-- At every budget above the affine piece, equality with the tangent
is possible only at the contact budget. -/
theorem strict_tangent (D : Plan g) (hm : D.mS < m) (hq : 0 ≤ q) (hne : q ≠ m) :
    D.rate q < D.rate m + D.slope m * (q-m) := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, hc, he⟩ := secant D hq h
    have hs := slope_lt D (hq.trans hc.1.le) hc.2 hm
    linarith only [he, mul_lt_mul_of_pos_right hs (sub_pos.mpr h)]
  · have hm' := (D.mL_pos.trans D.mL_lt_mS).trans hm
    obtain ⟨c, hc, he⟩ := secant D hm'.le h
    have hs := slope_lt D hm'.le hc.1 (hm.trans hc.1)
    linarith only [he, mul_lt_mul_of_pos_right hs (sub_pos.mpr h)]

theorem division_le (D : Plan g) (hq : 0 ≤ q) : division (q/g^2) ≤ D.rate q := by
  rcases hq.eq_or_lt with he | hp
  · rw [← he, D.rate_noise D.mL_pos.le]
    simp [division, noise]
  by_cases h : q ∈ Icc D.mS D.mMinus
  · exact ((D.division_eq_rate_iff hp).mpr h).le
  apply ((D.division_lt_rate_iff hp).mpr _).le
  by_contra! hh
  exact h hh

theorem fourth_price (D : Plan g) (hm : m ∈ Icc D.mMinus D.mPlus) :
    D.rate m = -log g + D.α (g,D.θ m)*m +
      WA g (D.α (g,D.θ m)) (D.h (g,D.θ m)) (D.z (g,D.θ m)) (D.r (g,D.θ m))/2 := by
  obtain ⟨hθ, he⟩ := D.θ_spec hm
  rw [D.rate_fourth hm.1 hm.2, Plan.fourth, (D.adm.tie _ hθ).mixedRate_eq]
  unfold budget at he
  rw [he]

/-- Every single-sender power, including zero, is strictly below the
tangent to the mixed schedule at an interior budget. -/
theorem division_tangent_lt (D : Plan g) (hm : m ∈ Ioo D.mMinus D.mPlus) (hq : 0 ≤ q) :
    log (g^2+q) - D.α (g,D.θ m)*q <
      WA g (D.α (g,D.θ m)) (D.h (g,D.θ m)) (D.z (g,D.θ m)) (D.r (g,D.θ m)) := by
  have ht : division ((q/2)/g^2) < D.rate m + D.slope m * (q/2-m) := by
    by_cases h : q/2 = m
    · rw [h, sub_self, mul_zero, add_zero, D.rate_fourth hm.1.le hm.2.le]
      exact D.division_lt_fourth ⟨hm.1, hm.2.le⟩
    exact (division_le D (by positivity : 0 ≤ q/2)).trans_lt
      (strict_tangent D (D.mS_lt_mMinus.trans hm.1) (by positivity) h)
  rw [div_div] at ht
  have hd := StartRates.division_price D.pos hq (D.α (g,D.θ m))
  unfold solo at hd
  rw [add_comm q] at hd
  rw [D.slope_fourth hm.1.le hm.2.le, fourth_price D (Ioo_subset_Icc_self hm)] at ht
  linarith only [ht, hd]

theorem mixed_le (hg : 0 < g) (hg' : g ≤ 1) (hv : Valid g b₁ b₂ v₁ v₂)
    (h₁ : 1-g ≤ b₁) (h₂ : b₂ ≤ 1-g) :
    L g α b₁ b₂ v₁ v₂ ≤ log (g^2+(b₁+b₂)) - α*(b₁+b₂) := by
  have hb₁ := hv.b₁_nn
  have hb₂ := hv.b₂_nn
  have hv₁ := hv.v₁_nn
  have hv₂ := hv.v₂_nn
  have hleft : (g+b₂+g*v₁)/(1+g*v₁) ≤ (g^2+g*b₂+b₁)/(g+b₁) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hv.v₁_le)]
  have hright : (g+b₁+g*v₂)/(1+g*v₂) ≤ g+b₁ := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (mul_nonneg hg.le hv₂) (sub_nonneg.mpr h₁)]
  refine (L_le_D ..).trans (sub_le_sub ?_ le_rfl)
  unfold D d
  calc
    _ ≤ log ((g^2+g*b₂+b₁)/(g+b₁)) + log (g+b₁) :=
      add_le_add (log_le_log (by positivity) hleft) (log_le_log (by positivity) hright)
    _ = log (g^2+g*b₂+b₁) := by rw [log_div (by positivity) (by positivity), sub_add_cancel]
    _ ≤ _ := log_le_log (by positivity) (by linarith only [mul_le_of_le_one_left hb₂ hg'])

theorem mixed_lt (D : Plan g) (hm : m ∈ Ioo D.mMinus D.mPlus)
    (hv : Valid g b₁ b₂ v₁ v₂) (h₁ : 1-g ≤ b₁) (h₂ : b₂ ≤ 1-g) :
    L g (D.α (g,D.θ m)) b₁ b₂ v₁ v₂ <
      WA g (D.α (g,D.θ m)) (D.h (g,D.θ m)) (D.z (g,D.θ m)) (D.r (g,D.θ m)) :=
  (mixed_le D.pos D.lt_one.le hv h₁ h₂).trans_lt
    (division_tangent_lt D hm (add_nonneg hv.b₁_nn hv.b₂_nn))

section Compact

/-- A logarithmic tangent with slope half the power price gives a
uniform upper bound outside a bounded set of scaled powers. -/
private theorem d_tangent {b v : ℝ} (hg : 0 < g) (hα : 0 < α)
    (hb : 0 ≤ b) (hv : 0 ≤ v) :
    d g b v ≤ α/2 * (1+g+b) - 1 - log (α/2) := by
  have he : (g+b+g*v)/(1+g*v) ≤ 1+g+b := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (add_nonneg hg.le hb) (mul_nonneg hg.le hv)]
  refine (log_le_log (by positivity) he).trans ?_
  have h := log_le_sub_one_of_pos (show 0 < α/2 * (1+g+b) by positivity)
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith only [h]

theorem L_tail (hg : 0 < g) (hα : 0 < α) (hv : Valid g b₁ b₂ v₁ v₂) :
    L g α b₁ b₂ v₁ v₂ ≤ α*(1+g) - 2 - 2*log (α/2) - α/2*(b₁+b₂) := by
  refine (L_le_D ..).trans ?_
  unfold D
  linarith only [d_tangent hg hα hv.b₁_nn hv.v₂_nn, d_tangent hg hα hv.b₂_nn hv.v₁_nn]

private abbrev Powers := ℝ × ℝ × ℝ × ℝ

private def phase (g α : ℝ) (x : Powers) := L g α x.1 x.2.1 x.2.2.1 x.2.2.2

private def feasible (g : ℝ) (x : Powers) : Prop :=
  Valid g x.1 x.2.1 x.2.2.1 x.2.2.2

private theorem closed_feasible (g : ℝ) : IsClosed {x | feasible g x} := by
  have h : {x | feasible g x} = {x : Powers | 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
      g^2*x.2.2.1 ≤ x.1 ∧ g^2*x.2.2.2 ≤ x.2.1} := by
    ext x
    exact ⟨fun h => ⟨h.v₁_nn,h.v₂_nn,h.v₁_le,h.v₂_le⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  rw [h, Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))

private theorem continuous_phase (hg : 0 < g) (α : ℝ) {x : Powers} (hv : feasible g x) :
    ContinuousAt (phase g α) x := by
  unfold feasible at hv
  have hb₁ := hv.b₁_nn
  have hb₂ := hv.b₂_nn
  have hv₁ := hv.v₁_nn
  have hv₂ := hv.v₂_nn
  unfold phase L D J d j
  fun_prop (disch := positivity)

/-- For fixed gain and positive price the best isolated phase exists,
even though there is no a priori upper bound on its power. -/
theorem exists_best_phase (hg : 0 < g) (hα : 0 < α) :
    ∃ b₁ b₂ v₁ v₂, Valid g b₁ b₂ v₁ v₂ ∧
      ∀ c₁ c₂ u₁ u₂, Valid g c₁ c₂ u₁ u₂ →
        L g α c₁ c₂ u₁ u₂ ≤ L g α b₁ b₂ v₁ v₂ := by
  let c := α*(1+g) - 2 - 2*log (α/2)
  let M := max 0 ((c - L g α 0 0 0 0)/(α/2))
  have hm : 0 ≤ M := le_max_left _ _
  let B : Powers := (M,M,M/g^2,M/g^2)
  let T := Icc (0 : Powers) B ∩ {x | feasible g x}
  have hc : IsCompact T := isCompact_Icc.inter_right (closed_feasible g)
  have hz : (0 : Powers) ∈ T := by
    have hp := div_nonneg hm (sq_nonneg g)
    refine ⟨⟨le_rfl, hm, hm, hp, hp⟩, le_rfl, le_rfl, ?_, ?_⟩ <;> simp
  have hf : ContinuousOn (phase g α) T :=
    fun _ hx => (continuous_phase hg α hx.2).continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn ⟨0,hz⟩ hf
  refine ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, hx.2, ?_⟩
  intro b₁ b₂ v₁ v₂ hv
  rcases le_total (b₁+b₂) M with h | h
  · have hb₁ := (le_add_of_nonneg_right hv.b₂_nn).trans h
    have hb₂ := (le_add_of_nonneg_left hv.b₁_nn).trans h
    have hv₁ : v₁ ≤ M/g^2 :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hv.v₁_le.trans hb₁)
    have hv₂ : v₂ ≤ M/g^2 :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hv.v₂_le.trans hb₂)
    have hmem : (b₁,b₂,v₁,v₂) ∈ T :=
      ⟨⟨⟨hv.b₁_nn, hv.b₂_nn, hv.v₁_nn, hv.v₂_nn⟩, hb₁, hb₂, hv₁, hv₂⟩, hv⟩
    change phase g α (b₁,b₂,v₁,v₂) ≤ phase g α x
    exact hmax hmem
  · have hl := (div_le_iff₀ (show 0 < α/2 by positivity)).mp
      ((le_max_right _ _).trans h)
    have htail : L g α b₁ b₂ v₁ v₂ ≤ L g α 0 0 0 0 := by
      unfold c at hl
      linarith only [L_tail hg hα hv, hl]
    apply htail.trans
    change phase g α 0 ≤ phase g α x
    exact hmax hz

/-- Strict loss in each phase implies a strict upper bound independent
of both the powers and the number of phases. -/
theorem uniform_lt (hg : 0 < g) (hα : 0 < α)
    (h : ∀ b₁ b₂ v₁ v₂, Valid g b₁ b₂ v₁ v₂ → L g α b₁ b₂ v₁ v₂ < w) :
    ∃ w' < w, ∀ b₁ b₂ v₁ v₂, Valid g b₁ b₂ v₁ v₂ → L g α b₁ b₂ v₁ v₂ ≤ w' := by
  obtain ⟨b₁,b₂,v₁,v₂,hv,hmax⟩ := exists_best_phase hg hα
  exact ⟨_, h b₁ b₂ v₁ v₂ hv, hmax⟩

end Compact
end Six.Separate
