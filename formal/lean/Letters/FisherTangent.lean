import Letters.Blachman
import Letters.SenderHeat
import Letters.GaussianBlock
import Letters.GaussianChannel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A supporting line for the entropy of an isotropic Gaussian mixture in
terms of its Fisher trace. The free positive parameter is the variance of
the reference Gaussian. The estimate does not require division by the
dimension or by the Fisher trace. -/
noncomputable section

namespace Letters.ShiftLaw
open Real MeasureTheory Entropy Filter Set
open scoped Topology

/-- Subtract a primitive of the linear bound for the Fisher trace.
Its derivative needs to agree with the bound only at positive times. -/
private theorem integrate_trace {h j : ℝ → ℝ} {m B L : ℝ} (hB : 0 < B)
    (hd : ∀ t, 0 ≤ t → HasDerivAt h (j t) t)
    (hj : ∀ t, 0 < t → j t ≤ (B / (B+t))^2 * j 0 + t*m/(B+t)^2)
    (hl : Tendsto (fun t => h t - m * log (B+t)) atTop (𝓝 L)) :
    L + m*(log B + 1) - B*j 0 ≤ h 0 := by
  let c := B^2 * j 0 - B*m
  let f (t : ℝ) := h t - m * log (B+t) + c / (B+t)
  have df (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (j t - m * (1/(B+t)) + (0*(B+t)-c*1)/(B+t)^2) t := by
    have hu : HasDerivAt (fun x => B+x) 1 t := (hasDerivAt_id' t).const_add B
    have hp : B+t ≠ 0 := by positivity
    exact ((hd t ht).sub ((hu.log hp).const_mul m)).add
      ((hasDerivAt_const t c).fun_div hu hp)
  have hanti : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (df t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (df t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have ht' : 0 < t := ht
      rw [(df t ht'.le).deriv]
      have h := hj t ht'
      unfold c
      field_simp at h ⊢
      linarith only [h]
  have hf : Tendsto f atTop (𝓝 L) := by
    have hu : Tendsto (fun t : ℝ => B+t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    simpa only [add_zero] using hl.add ((tendsto_const_nhds (x := c)).div_atTop hu)
  have hu : L ≤ f 0 := by
    apply le_of_tendsto hf
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [f,c,add_zero] at hu
  field_simp at hu
  linarith only [hu]

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (q : Law ι) (z : ι → E)

theorem doubled_entropy_zero :
    2 * entropy q (0 : ι → E) =
      (Module.finrank ℝ E : ℝ) * log (2*Real.pi*exp 1) := by
  have he : Entropy.pdf q (0 : ι → E) = GaussianList.pdf 1 := by
    funext y
    change (∑ i, atom q (0 : ι → E) i y) = _
    simp only [GaussianBlock.atom_eq, Pi.zero_apply, sub_zero, ← Finset.sum_mul, q.total, one_mul]
  unfold entropy Entropy.loss
  rw [he, GaussianChannel.gaussian_entropy E one_pos, mul_one,
    log_mul (show 2*Real.pi ≠ 0 by positivity) (exp_pos _).ne',log_exp]
  ring

/-- At large variance the rescaled centers tend to zero. The normalizing
logarithm can use any positive reference variance. -/
theorem heat_entropy_limit {s B : ℝ} (hB : 0 < B) :
    Tendsto (fun t => 2 * scaledEntropy (√(s^2+t)) q z -
      (Module.finrank ℝ E : ℝ) * log (B+t)) atTop
      (𝓝 ((Module.finrank ℝ E : ℝ) * log (2*Real.pi*exp 1))) := by
  have ht : Tendsto (fun t : ℝ => s^2+t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hu : Tendsto (fun t : ℝ => B+t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hv : Tendsto (fun t => units (√(s^2+t)) z) atTop (𝓝 0) := by
    have hi := (tendsto_sqrt_atTop.comp ht).inv_tendsto_atTop
    have hh := hi.smul (tendsto_const_nhds (x := z))
    rw [zero_smul] at hh
    exact hh
  have he : Tendsto (fun t => entropy q (units (√(s^2+t)) z)) atTop
      (𝓝 (entropy q (0 : ι → E))) :=
    (InformationDerivative.differentiable_entropy q).continuous.continuousAt.tendsto.comp hv
  have hr : Tendsto (fun t => (s^2+t)/(B+t)) atTop (𝓝 1) := by
    have ha := ((tendsto_const_nhds (x := s^2-B)).div_atTop hu).const_add 1
    rw [add_zero] at ha
    refine ha.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
    field_simp
    ring
  have hl := (he.const_mul 2).add ((hr.log one_ne_zero).const_mul
    (Module.finrank ℝ E : ℝ))
  rw [log_one,mul_zero,add_zero,doubled_entropy_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
  have hp : 0 < s^2+t := by positivity
  rw [scaledEntropy_eq (sqrt_pos.mpr hp),log_sqrt hp.le,
    log_div hp.ne' (by positivity)]
  ring

/-- The entropy bound tangent at Gaussian variance B. The dimension can
be zero, and B can be chosen independently of the noise variance. -/
theorem fisher_tangent {s B : ℝ} (hs : 0 < s) (hB : 0 < B) :
    (Module.finrank ℝ E : ℝ) * (log (2*Real.pi*exp 1*B) + 1) -
      B * scaledFisher s q z ≤ 2 * scaledEntropy s q z := by
  let h (t : ℝ) := 2 * scaledEntropy (√(s^2+t)) q z
  let j (t : ℝ) := scaledFisher (√(s^2+t)) q z
  have hz : j 0 = scaledFisher s q z := by simp only [j,add_zero,sqrt_sq hs.le]
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt h (j t) t := by
    have hu : HasDerivAt (fun x => s^2+x) 1 t := (hasDerivAt_id' t).const_add _
    have ht' : 0 < s^2+t := by positivity
    have hh := ((scaledEntropy_derivative q z ht').comp t hu).const_mul 2
    rw [mul_one,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
    exact hh
  have hb (t : ℝ) (ht : 0 < t) :
      j t ≤ (B / (B+t))^2 * j 0 + t*Module.finrank ℝ E / (B+t)^2 := by
    rw [hz]
    exact blachman q z hs ht hB
  have hu := integrate_trace hB hd hb (heat_entropy_limit q z (s := s) hB)
  rw [hz,show h 0 = 2 * scaledEntropy s q z by simp only [h,add_zero,sqrt_sq hs.le]] at hu
  rw [log_mul (show 2*Real.pi*exp 1 ≠ 0 by positivity) hB.ne']
  linarith only [hu]

end Letters.ShiftLaw
