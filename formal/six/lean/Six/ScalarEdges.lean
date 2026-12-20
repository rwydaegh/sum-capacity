import Six.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The two ends of the mixture and the transition between the last
two rate formulas. Derivatives below are with respect to scaled power. -/
noncomputable section

namespace Six

open Real

variable {g α h z r s t θ m : ℝ}

theorem JA_factor (g z r : ℝ) :
    Z g z r ^ 2 - K g z * (1 + (1+g)*r) = (z - g^2*r) * (z - 1 + g - r) := by
  unfold Z K
  ring

theorem JS_factor (g s t : ℝ) :
    (s+g+t)*(s+g^2) - (s+g)*Zs g s t = t*(1-g)*K g s := by
  unfold Zs K
  ring

private theorem k_pos (hg : 0 ≤ g) (hs : 0 < s) : 0 < K g s := by
  unfold K
  positivity

theorem JS_pos (hg : 0 ≤ g) (hg1 : g < 1) (hs : 0 < s) (ht : 0 < t) :
    0 < JS g s t := by
  have hd : 0 < (s+g)*Zs g s t := by unfold Zs; positivity
  apply log_pos
  rw [one_lt_div hd, ← sub_pos, JS_factor]
  exact mul_pos (mul_pos ht (sub_pos.mpr hg1)) (k_pos hg hs)

theorem JS_zero (hg : 0 ≤ g) (hs : 0 < s) : JS g s 0 = 0 := by
  have hd : 0 < (s+g)*(s+g^2) := by positivity
  simp only [JS, Zs, add_zero, mul_one, div_self hd.ne', log_one]

/-- The nonzero factors exclude the other cases where the real logarithm
could vanish. The test allows t of either sign. -/
theorem JS_eq_zero_iff (hg : 0 ≤ g) (hg1 : g < 1) (hs : 0 < s)
    (hu : 0 < s+g+t) (hv : 0 < Zs g s t) : JS g s t = 0 ↔ t = 0 := by
  refine ⟨fun he => ?_, fun he => he ▸ JS_zero hg hs⟩
  have hd : 0 < (s+g)*Zs g s t := by positivity
  have hq := eq_one_of_pos_of_log_eq_zero
    (div_pos (mul_pos hu (show 0 < s+g^2 by positivity)) hd) he
  rw [div_eq_one_iff_eq hd.ne', ← sub_eq_zero, JS_factor] at hq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right (k_pos hg hs).ne')).resolve_right
    (sub_pos.mpr hg1).ne'

theorem JA_eq_zero_iff (hg : 0 ≤ g) (hr : 0 ≤ r) (hz : g^2*r < z) :
    JA g z r = 0 ↔ r = z-1+g := by
  have hz' := lt_of_le_of_lt (by positivity : 0 ≤ g^2*r) hz
  have hd : 0 < Z g z r ^ 2 := by unfold Z; positivity
  have hn := mul_pos (k_pos hg hz') (show 0 < 1 + (1+g)*r by positivity)
  constructor
  · intro he
    unfold JA at he
    have hu := eq_one_of_pos_of_log_eq_zero (div_pos hn hd) (by linarith only [he])
    rw [div_eq_one_iff_eq hd.ne'] at hu
    have hf := JA_factor g z r
    rw [hu, sub_self] at hf
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left (sub_pos.mpr hz).ne')).symm
  · intro he
    have hf := JA_factor g z r
    rw [← he, sub_self, mul_zero] at hf
    rw [JA, ← sub_eq_zero.mp hf, div_self hd.ne', log_one, mul_zero]


/-- The two S stationarity equations at zero common power. Both directions
hold also at zero gain. -/
theorem left_stationarity_iff (hg : 0 ≤ g) (hg1 : g < 1) (hs : 0 < s) :
    (α = (1-g*h)/Zs g s 0 + g*h*(1/(s+g+(0:ℝ)) + 1/(s+g^2) - 1/(s+g)) ∧
     α = g*(1-g*h)/Zs g s 0 + h/(s+g+(0:ℝ))) ↔
      α = 1/(s+g^2) ∧ h = (s+g)/K g s := by
  have hp : 0 < s+g := by positivity
  have hq : 0 < s+g^2 := by positivity
  have hk := k_pos hg hs
  simp only [Zs, add_zero, mul_one, add_sub_cancel_left]
  rw [show (1-g*h)/(s+g^2)+g*h*(1/(s+g^2)) = 1/(s+g^2) by ring]
  refine and_congr_right fun hα => ?_
  rw [hα, eq_div_iff hk.ne']
  have he : 1/(s+g^2) - (g*(1-g*h)/(s+g^2) + h/(s+g)) =
      (1-g)*((s+g) - h*K g s) / ((s+g^2)*(s+g)) := by
    unfold K
    field_simp
    ring
  rw [← sub_eq_zero, he, div_eq_zero_iff, mul_eq_zero]
  simp only [(sub_pos.mpr hg1).ne', (mul_pos hq hp).ne', false_or, or_false,
    sub_eq_zero, eq_comm (a := s+g)]

theorem right_factors (hr : r = z-1+g) :
    Z g z r = K g z ∧ 1 + (1+g)*r = K g z := by
  subst r
  unfold Z K
  constructor <;> ring

/-- On the nontrivial zero of J_A both stationarity equations fix the
multipliers. These same multipliers solve the equations along the fifth
branch. -/
theorem right_stationarity_iff (hg : 0 ≤ g) (hg1 : g < 1) (hr : 0 ≤ r)
    (he : r = z-1+g) :
    (α = (1-2*g*h)/Z g z r + g*h*(1+g)/K g z ∧
     0 = (1-2*g*h)/Z g z r - 1/(1+g*r) + h*(1+g)/(1+(1+g)*r)) ↔
      α = 1/((1+g*r)*K g z) ∧ h = r/((1-g)*(1+g*r)) := by
  obtain ⟨hz, hk⟩ := right_factors he
  have hp : 0 < 1+g*r := by positivity
  have hq : 0 < K g z := hk ▸ (by positivity : 0 < 1+(1+g)*r)
  have hc : 0 < (1-g)*(1+g*r) := mul_pos (sub_pos.mpr hg1) hp
  rw [hz, hk]
  have hi : (1-2*g*h)/K g z - 1/(1+g*r) + h*(1+g)/K g z =
      (h*((1-g)*(1+g*r)) - r) / ((1+g*r)*K g z) := by
    field_simp
    linear_combination hk
  rw [hi, eq_comm (a := (0:ℝ)), div_eq_zero_iff, or_iff_left (mul_pos hp hq).ne',
    sub_eq_zero, ← eq_div_iff hc.ne']
  refine and_congr_left fun hh => ?_
  rw [hh]
  apply Iff.of_eq
  congr 1
  field_simp
  ring

theorem Tie.left_edge (hT : Tie g 1 α h z r s t)
    (hg : 0 ≤ g) (hg1 : g < 1) (hs : 0 < s)
    (hu : 0 < s+g+t) (hv : 0 < Zs g s t) :
    t = 0 ∧ middle 1 z s g t = s/2 ∧ α = 1/(s+g^2) ∧ h = (s+g)/K g s := by
  have ht := (JS_eq_zero_iff hg hg1 hs hu hv).mp (by simpa using hT.common)
  subst t
  exact ⟨rfl, by unfold middle; ring, (left_stationarity_iff hg hg1 hs).mp ⟨hT.s_eq,hT.t_eq⟩⟩

theorem Tie.right_edge (hT : Tie g 0 α h z r s t)
    (hg : 0 ≤ g) (hg1 : g < 1) (hr : 0 ≤ r) (hz : g^2*r < z) :
    r = z-1+g ∧ middle 0 z s g t = z ∧ Z g z r = K g z ∧
      1+(1+g)*r = K g z ∧ α = 1/((1+g*r)*K g z) ∧ h = r/((1-g)*(1+g*r)) := by
  have he := (JA_eq_zero_iff hg hr hz).mp (by simpa using hT.common)
  obtain ⟨h₁,h₂⟩ := right_factors he
  exact ⟨he, by unfold middle; ring, h₁, h₂,
    (right_stationarity_iff hg hg1 hr he).mp ⟨hT.z_eq,hT.r_eq⟩⟩


section Rates

theorem K_scaled (hg : 0 < g) (m : ℝ) :
    K g m = g^2 * H g (m/g^2) := by
  unfold K H
  field_simp

theorem x_scaled (hg : 0 < g) (m : ℝ) : x g (m/g^2) = g * (m-1+g) := by
  unfold x
  field_simp

theorem fifth_factor (g m : ℝ) :
    (1+g)*(1+g*(m-1+g)) = 1+g*K g m := by
  unfold K
  ring

private theorem k_nonneg_power (hg : 0 < g) (hm : 0 ≤ m) : 0 < K g m := by
  unfold K
  positivity

theorem fifth_den_pos (hg : 0 < g) (hm : 0 ≤ m) : 0 < 1+g*(m-1+g) := by
  have hk := k_nonneg_power hg hm
  have he := fifth_factor g m
  exact pos_of_mul_pos_right (he.trans_gt (by positivity)) (by positivity)

theorem fifth_scaled (hg : 0 < g) (m : ℝ) :
    fifth g (m/g^2) = log ((K g m / g) / (1+g*(m-1+g))) := by
  rw [fifth, x_scaled hg, K_scaled hg, sq, mul_assoc, mul_div_cancel_left₀ _ hg.ne']

theorem sixth_scaled (hg : 0 < g) (m : ℝ) :
    sixth g (m/g^2) = log (K g m * (1+g)^2 / (4*g^3)) / 2 := by
  rw [sixth, K_scaled hg]
  congr 2
  field_simp

theorem hasDerivAt_division (hg : 0 < g) (hm : 0 ≤ m) :
    HasDerivAt (fun y => division (y/g^2)) (1/(2*m+g^2)) m := by
  have h := ((((hasDerivAt_id' m).div_const (g^2)).const_mul 2).const_add 1).log
    (by dsimp; positivity)
  refine (h.div_const 2).congr_deriv ?_
  field_simp
  ring

private theorem K_deriv (g m : ℝ) : HasDerivAt (K g) (1+g) m := by
  unfold K
  simpa only [mul_one] using (((hasDerivAt_id' m).const_mul (1+g)).const_add (g^2))

theorem hasDerivAt_fifth (hg : 0 < g) (hm : 0 ≤ m) :
    HasDerivAt (fun y => fifth g (y/g^2)) (1 / (K g m * (1+g*(m-1+g)))) m := by
  have hk := k_nonneg_power hg hm
  have hd := fifth_den_pos hg hm
  have h := ((((hasDerivAt_id' m).sub_const 1).add_const g).const_mul g).const_add 1
  have hq := ((K_deriv g m).div_const g).fun_div h hd.ne'
  simp_rw [fifth_scaled hg]
  refine (hq.log (div_pos (div_pos hk hg) hd).ne').congr_deriv ?_
  field_simp
  linear_combination fifth_factor g m

theorem hasDerivAt_sixth (hg : 0 < g) (hm : 0 ≤ m) :
    HasDerivAt (fun y => sixth g (y/g^2)) ((1+g)/(2*K g m)) m := by
  have hk := k_nonneg_power hg hm
  have h := ((K_deriv g m).mul_const ((1+g)^2)).div_const (4*g^3)
  simp_rw [sixth_scaled hg]
  refine ((h.log (by dsimp; positivity)).div_const 2).congr_deriv ?_
  field_simp

/-- At the left end the last term of the mixed rate is the whole
time-division sum. -/
theorem mixedRate_left (hg : 0 < g) (hs : 0 < s) (z r : ℝ) :
    mixedRate g 1 z r s 0 = division ((s/2)/g^2) := by
  have h : 1 + 2 * (s/2/g^2) = (s+g^2)/g^2 := by field_simp; ring
  simp only [mixedRate, Zs, division, sub_self, zero_mul, add_zero, mul_one, h]
  rw [log_div (by positivity) (by positivity), log_pow]
  push_cast
  ring

theorem mixedRate_right (hg : 0 < g) (hr : 0 ≤ r) (he : r = z-1+g) (s t : ℝ) :
    mixedRate g 0 z r s t = fifth g (z/g^2) := by
  have hk : 0 < K g z := (right_factors he).2 ▸ (by positivity : 0 < 1+(1+g)*r)
  simp only [mixedRate, sub_zero, one_mul, zero_div, zero_mul, add_zero, fifth_scaled hg,
    (right_factors he).1, ← he]
  rw [log_div hk.ne' (by positivity), log_div (div_pos hk hg).ne' (by positivity),
    log_div hk.ne' hg.ne']
  ring

theorem division_slope_pos (hg : 0 < g) (hm : 0 ≤ m) :
    0 < deriv (fun y => division (y/g^2)) m := by
  rw [(hasDerivAt_division hg hm).deriv]
  positivity

theorem fifth_slope_pos (hg : 0 < g) (hm : 0 ≤ m) :
    0 < deriv (fun y => fifth g (y/g^2)) m := by
  rw [(hasDerivAt_fifth hg hm).deriv]
  exact one_div_pos.mpr (mul_pos (k_nonneg_power hg hm) (fifth_den_pos hg hm))

theorem sixth_slope_pos (hg : 0 < g) (hm : 0 ≤ m) :
    0 < deriv (fun y => sixth g (y/g^2)) m := by
  rw [(hasDerivAt_sixth hg hm).deriv]
  unfold K
  positivity

theorem division_slope_strictAnti (hg : 0 < g) :
    StrictAntiOn (deriv (fun y => division (y/g^2))) (Set.Ici 0) := by
  intro u hu v hv huv
  rw [(hasDerivAt_division hg hu).deriv, (hasDerivAt_division hg hv).deriv]
  change 0 ≤ u at hu
  apply one_div_lt_one_div_of_lt (by positivity)
  gcongr

theorem fifth_slope_strictAnti (hg : 0 < g) :
    StrictAntiOn (deriv (fun y => fifth g (y/g^2))) (Set.Ici 0) := by
  intro u hu v hv huv
  rw [(hasDerivAt_fifth hg hu).deriv, (hasDerivAt_fifth hg hv).deriv]
  have hk : K g u < K g v := by unfold K; gcongr
  have hd : 1+g*(u-1+g) < 1+g*(v-1+g) := by gcongr
  apply one_div_lt_one_div_of_lt (mul_pos (k_nonneg_power hg hu) (fifth_den_pos hg hu))
  exact (mul_lt_mul_of_pos_right hk (fifth_den_pos hg hu)).trans
    (mul_lt_mul_of_pos_left hd (k_nonneg_power hg hv))

theorem sixth_slope_strictAnti (hg : 0 < g) :
    StrictAntiOn (deriv (fun y => sixth g (y/g^2))) (Set.Ici 0) := by
  intro u hu v hv huv
  rw [(hasDerivAt_sixth hg hu).deriv, (hasDerivAt_sixth hg hv).deriv]
  apply div_lt_div_of_pos_left (by positivity) (mul_pos (by norm_num) (k_nonneg_power hg hu))
  unfold K
  gcongr

end Rates


section Joins

theorem Tie.left_join (hT : Tie g 1 α h z r s t)
    (hg : 0 < g) (hg1 : g < 1) (hs : 0 < s)
    (hu : 0 < s+g+t) (hv : 0 < Zs g s t) :
    mixedRate g 1 z r s t = division (middle 1 z s g t / g^2) ∧
      HasDerivAt (fun m => division (m/g^2)) α (middle 1 z s g t) := by
  obtain ⟨ht,hm,hα,_⟩ := hT.left_edge hg.le hg1 hs hu hv
  rw [hm,ht,hα]
  refine ⟨mixedRate_left hg hs z r, ?_⟩
  exact (hasDerivAt_division hg (by positivity : 0 ≤ s/2)).congr_deriv (by ring)

theorem Tie.right_join (hT : Tie g 0 α h z r s t)
    (hg : 0 < g) (hg1 : g < 1) (hr : 0 ≤ r) (hz : g^2*r < z) :
    mixedRate g 0 z r s t = fifth g (middle 0 z s g t / g^2) ∧
      HasDerivAt (fun m => fifth g (m/g^2)) α (middle 0 z s g t) := by
  obtain ⟨he,hm,_,_,hα,_⟩ := hT.right_edge hg.le hg1 hr hz
  rw [hm,hα]
  refine ⟨mixedRate_right hg hr he s t, ?_⟩
  exact (hasDerivAt_fifth hg ((by positivity : 0 ≤ g^2*r).trans hz.le)).congr_deriv
    (by rw [← he, mul_comm (K g z)])

theorem K_star (hg : 0 < g) : K g (g^2 * star g) = g⁻¹ := by
  unfold K star
  field_simp
  ring

theorem H_star (hg : 0 < g) : H g (star g) = g⁻¹^3 := by
  rw [H, star, mul_div_cancel₀ _ (by positivity : 1+g ≠ 0)]
  ring

theorem fifth_den_star (hg : 0 < g) :
    1+g*(g^2 * star g-1+g) = 2/(1+g) := by
  rw [eq_div_iff (by positivity), mul_comm, fifth_factor, K_star hg,
    mul_inv_cancel₀ hg.ne']
  norm_num

theorem x_star (hg : 0 < g) : 1 + x g (star g) = 2/(1+g) := by
  have he := x_scaled hg (g^2 * star g)
  rw [mul_div_cancel_left₀ _ (by positivity : g^2 ≠ 0)] at he
  rw [he, fifth_den_star hg]

theorem star_scaled_pos (hg : 0 < g) (hg1 : g < 1) : 0 < g^2 * star g := by
  have hi := one_lt_inv₀ hg |>.mpr hg1
  unfold star
  exact mul_pos (by positivity) (div_pos (sub_pos.mpr (one_lt_pow₀ hi (by decide)))
    (by positivity))

theorem star_scaled_lt (hg : 0 < g) : g^2 * star g < 1/g := by
  have hk := K_star hg
  rw [one_div]
  unfold K at hk
  by_contra! h
  have hm := (inv_pos.mpr hg).trans_le h
  nlinarith [mul_pos hg hm]

/-- At the final transition both formulas have the same value and the
same derivative with respect to m. -/
theorem last_join (hg : 0 < g) (hg1 : g < 1) :
    fifth g (star g) = log ((1+g)/(2*g^2)) ∧
    sixth g (star g) = log ((1+g)/(2*g^2)) ∧
    HasDerivAt (fun m => fifth g (m/g^2)) (g*(1+g)/2) (g^2*star g) ∧
    HasDerivAt (fun m => sixth g (m/g^2)) (g*(1+g)/2) (g^2*star g) := by
  have hm := (star_scaled_pos hg hg1).le
  refine ⟨?_, ?_, (hasDerivAt_fifth hg hm).congr_deriv ?_,
    (hasDerivAt_sixth hg hm).congr_deriv ?_⟩
  · rw [fifth, H_star hg, x_star hg]
    congr 1
    field_simp
  · rw [sixth, H_star hg, show g⁻¹^3*(1+g)^2/(4*g) = ((1+g)/(2*g^2))^2 by
      field_simp
      ring, log_pow]
    push_cast
    ring
  · rw [K_star hg, fifth_den_star hg]
    field_simp
  · rw [K_star hg]
    field_simp

end Joins


section Comparison

/-- An elementary uniform estimate on the high-power interval.
The bound m ≥ 5/2 is convenient since the endpoint tends to e. -/
private theorem fifth_comparison (hg : 0 < g) (hg' : g ≤ 1/100)
    (hm : 5/2 ≤ m) (hm' : m ≤ 1/g) :
    (g^2+2*m)*(1+g*(m-1+g))^2 < K g m ^ 2 := by
  have hp : 0 < m := by linarith
  have hgm : g*m ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hg).mp hm'
  have hu : g*m ≤ m/100 := by linarith only [mul_le_mul_of_nonneg_right hg' hp.le]
  have hsq : (g*m)^2 ≤ g*m := pow_le_of_le_one (by positivity) hgm (by decide)
  have hc : 1+g*(m-1+g) ≤ 1+g*m := by
    gcongr
    linarith
  have hd : (1+g*(m-1+g))^2 ≤ 9/20*m := by
    refine (pow_le_pow_left₀ (fifth_den_pos hg hp.le).le hc 2).trans ?_
    linarith only [hsq, hu, hm]
  have he : g^2+2*m ≤ 21/10*m := by
    linarith only [hm, pow_le_pow_left₀ hg.le hg' 2]
  have hk : m ≤ K g m := by
    unfold K
    linarith only [sq_nonneg g, (mul_pos hg hp).le]
  calc
    _ ≤ 21/10*m*(9/20*m) := mul_le_mul he hd (sq_nonneg _) (by positivity)
    _ < m^2 := by linarith only [sq_pos_of_pos hp]
    _ ≤ _ := pow_le_pow_left₀ hp.le hk 2

/-- Strict separation throughout the fifth range once its left endpoint
is at least 5/2 in scaled units. -/
theorem division_lt_fifth (hg : 0 < g) (hg' : g ≤ 1/100)
    (hm : 5/2 ≤ m) (hm' : m ≤ g^2 * star g) :
    division (m/g^2) < fifth g (m/g^2) := by
  have hm₀ : 0 < m := by linarith
  have hd := fifth_den_pos hg hm₀.le
  have he := fifth_comparison hg hg' hm (hm'.trans (star_scaled_lt hg).le)
  have hlog (u : ℝ) : log u * 2 = log (u^2) := by rw [log_pow]; push_cast; ring
  rw [division, fifth_scaled hg, div_lt_iff₀ (by norm_num : (0:ℝ) < 2), hlog]
  apply log_lt_log (by positivity)
  field_simp
  linarith only [he]

/-- The sixth formula is above time division even below its range
of use, for all sufficiently small gains. -/
theorem division_lt_sixth {P : ℝ} (hg : 0 < g) (hg' : g ≤ 1/8) (hP : 0 ≤ P) :
    division P < sixth g P := by
  rw [division, sixth]
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply log_lt_log (by positivity)
  rw [lt_div_iff₀ (by positivity)]
  have he : 8*g*P ≤ (1+g)^3*P := by
    apply mul_le_mul_of_nonneg_right _ hP
    exact (by linarith : 8*g ≤ 1).trans (one_le_pow₀ (by linarith))
  unfold H
  linarith only [he, hg', sq_nonneg g, hg]

open Filter
open scoped Topology

/-- The last join tends to infinity at the reciprocal-gain scale. -/
theorem star_scaled_limit : Tendsto (fun g => g * (g^2 * star g)) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun g : ℝ => (1-g^3)/(1+g)) 0 :=
    (continuousAt_const.sub (continuousAt_id.pow 3)).div
      (continuousAt_const.add continuousAt_id) (by change (1:ℝ)+0 ≠ 0; norm_num)
  have hl : Tendsto (fun g : ℝ => (1-g^3)/(1+g)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  unfold star
  field_simp

/-- The high-power comparisons and ordering hold simultaneously for
any right endpoint with the limiting value supplied by the middle curve. -/
theorem high_comparison {b : ℝ → ℝ} (hb : Tendsto b (𝓝[>] 0) (𝓝 (exp 1))) :
    ∀ᶠ g : ℝ in 𝓝[>] 0,
      b g < g^2 * star g ∧
      (∀ m : ℝ, b g ≤ m → m ≤ g^2 * star g → division (m/g^2) < fifth g (m/g^2)) ∧
      (∀ m : ℝ, g^2 * star g ≤ m → division (m/g^2) < sixth g (m/g^2)) := by
  have hi : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hl : Tendsto (fun g => g * b g) (𝓝[>] 0) (𝓝 0) := by simpa using hi.mul hb
  filter_upwards [self_mem_nhdsWithin, hi.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)),
    hb.eventually (lt_mem_nhds (show 5/2 < exp 1 by linarith [exp_one_gt_d9])),
    hl.eventually_lt star_scaled_limit zero_lt_one] with g hg hg' he h
  change 0 < g at hg
  have hs : b g < g^2 * star g := lt_of_mul_lt_mul_left h hg.le
  refine ⟨hs, fun m hm hm' => division_lt_fifth hg hg'.le (he.le.trans hm) hm', ?_⟩
  intro m hm
  have hm' : 0 < m := (star_scaled_pos hg (by linarith)).trans_le hm
  exact division_lt_sixth hg (by linarith) (by positivity)

end Comparison

end Six
