import Letters.ScoreAxes
import Letters.ScoreUpper
import Letters.SenderMonotone
import Letters.LinearChaos

/-! Pair the projected score after heating with the noise estimate on the
other side. The two sides retain their own labels and private inputs.
All energies and inner products here are totals over the letter. -/

noncomputable section

namespace Letters.WarmPair

open MeasureTheory ProbabilityTheory Channel Real ScoreAxes
open scoped RealInnerProductSpace

variable {n : ℕ} (u v : Sender n)
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) (s : Finset (Fin n))
    {t t' a ρ w R : ℝ}

theorem proj_memLp (ha : 0 < a) :
    MemLp (fun p => proj e s (u.f a p.1 p.2)) 2 u.law :=
  (u.memLp_f ha).continuousLinearMap_comp (proj e s)

private theorem inner_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f h : Ω → Space n} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    Integrable (fun p => ⟪f p, h p⟫) μ :=
  (hf.norm.integrable_mul hh.norm).mono'
    (hf.aestronglyMeasurable.inner hh.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

/-- The score is a function of the observation. Against the score, the
standard noise can therefore be replaced by its conditional mean. -/
theorem proj_noise (ha : 0 < a) :
    (∫ p, ⟪proj e s (u.f a p.1 p.2), p.2⟫ ∂u.law) =
      √a * ∑ i ∈ s, u.projected a (e i) := by
  have h := u.score_test ha (k := fun y => proj e s (u.score a y))
    ((proj e s).continuous.measurable.comp (u.measurable_score a)) (proj_memLp u e s ha)
  change (∫ p, ⟪proj e s (u.f a p.1 p.2), u.f a p.1 p.2⟫ ∂u.law) =
    ∫ p, ⟪proj e s (u.f a p.1 p.2), (√a)⁻¹ • p.2⟫ ∂u.law at h
  simp_rw [proj_self, real_inner_smul_right] at h
  rw [proj_energy e s u (u.memLp_f ha), integral_const_mul] at h
  rw [h, mul_inv_cancel_left₀ (sqrt_pos.mpr ha).ne']

/-- Error of the estimated standard noise on the axes in s. Multiplying
its energy by the variance gives the signal estimation error. -/
theorem projected_error (hw : 0 < w) (ht : w ≤ t) (ht1 : t ≤ 1)
    (hv : ∑ i ∈ s, (1 - v.projected 1 (e i)) ≤ R) :
    (∫ p, ‖proj e s (p.2 - √t • v.f t p.1 p.2)‖ ^ 2 ∂v.law) ≤ R / w := by
  have ht0 := hw.trans_le ht
  rw [le_div_iff₀' hw]
  refine (mul_le_mul_of_nonneg_right ht (integral_nonneg fun _ => sq_nonneg _)).trans ?_
  have he (p : (v.W × v.I) × Space n) :
      t * ‖proj e s (p.2 - √t • v.f t p.1 p.2)‖ ^ 2 =
        ‖proj e s (√t • p.2 - t • v.f t p.1 p.2)‖ ^ 2 := by
    have hz : √t • p.2 - t • v.f t p.1 p.2 = √t • (p.2 - √t • v.f t p.1 p.2) := by
      rw [smul_sub, smul_smul, mul_self_sqrt ht0.le]
    rw [hz, map_smul, norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt ht0.le]
  have hi : MemLp (fun p => √t • p.2 - t • v.f t p.1 p.2) 2 v.law :=
    (v.memLp_noise.const_smul (√t)).sub ((v.memLp_f ht0).const_smul t)
  rw [← integral_const_mul]
  simp_rw [he, proj_sq]
  rw [integral_finsetSum _ (fun i _ => (hi.const_inner (𝕜 := ℝ) (e i)).integrable_sq)]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hv
  rw [v.mmse_eq ht0]
  simpa only [e.orthonormal.1 i, one_pow, one_mul] using v.mmse_monotone ht0 ht1 (e i)

private theorem error_centered (ht : 0 < t) :
    (∫ p, proj e s (p.2 - √t • v.f t p.1 p.2) ∂v.law) = 0 := by
  have hf : Integrable (fun p => √t • v.f t p.1 p.2) v.law := ((v.memLp_f ht).const_smul (√t)).integrable (by simp)
  have hg := v.memLp_noise.integrable (by simp)
  have hz : (∫ p, p.2 ∂v.law) = 0 := by
    rw [Sender.law, integral_fun_snd (fun z => z), integral_id_stdGaussian, smul_zero]
  have hi : Integrable (fun p => p.2 - √t • v.f t p.1 p.2) v.law := hg.sub hf
  rw [(proj e s).integral_comp_comm hi, integral_sub hg hf, hz,
    integral_smul, v.integral_f ht, smul_zero, sub_zero, map_zero]

private theorem fresh_zero (ha : 0 < a) :
    (∫ z, ⟪proj e s (u.f a z.1.1 z.2.1), z.2.2⟫ ∂SharedNoise.law u v) = 0 := by
  have hp : MeasurePreserving (fun z : SharedNoise.Sample u v => (z.1.2, z.2.2))
      (SharedNoise.law u v) v.law := measurePreserving_snd.prod measurePreserving_snd
  have hf := (proj_memLp u e s ha).comp_measurePreserving (u.first_sample v)
  have hi : Integrable (fun z => ⟪proj e s (u.f a z.1.1 z.2.1), z.2.2⟫) (SharedNoise.law u v) :=
    inner_integrable hf (v.memLp_noise.comp_measurePreserving hp)
  have hg : Integrable (fun z : Space n => z) (stdGaussian (Space n)) := IsGaussian.integrable_id
  unfold SharedNoise.law at hi ⊢
  rw [integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_right_ae] with ij hij
  rw [integral_prod _ hij]
  simp_rw [integral_inner hg, integral_id_stdGaussian, inner_zero_right, integral_zero]
  rfl

/-- Pairing with the other standard noise, before replacing that noise
by its conditional mean. The fresh Gaussian term integrates to zero. -/
theorem correlated_noise (ha : 0 < a) (r : ℝ) :
    (∫ z, ⟪proj e s (u.f a z.1.1 z.2.1), SharedNoise.correlated r z.2⟫
      ∂SharedNoise.law u v) = r * (√a * ∑ i ∈ s, u.projected a (e i)) := by
  have hp : MeasurePreserving (fun z : SharedNoise.Sample u v => (z.1.2, z.2.2))
      (SharedNoise.law u v) v.law := measurePreserving_snd.prod measurePreserving_snd
  have hf := (proj_memLp u e s ha).comp_measurePreserving (u.first_sample v)
  have hi : Integrable (fun z => ⟪proj e s (u.f a z.1.1 z.2.1), z.2.1⟫) (SharedNoise.law u v) :=
    inner_integrable hf (u.memLp_noise.comp_measurePreserving (u.first_sample v))
  have hj : Integrable (fun z => ⟪proj e s (u.f a z.1.1 z.2.1), z.2.2⟫) (SharedNoise.law u v) :=
    inner_integrable hf (v.memLp_noise.comp_measurePreserving hp)
  have he : (∫ z, ⟪proj e s (u.f a z.1.1 z.2.1), z.2.1⟫ ∂SharedNoise.law u v) =
      √a * ∑ i ∈ s, u.projected a (e i) :=
    ((u.first_sample v).hasLaw.integral_comp
      (inner_integrable (proj_memLp u e s ha) u.memLp_noise).aestronglyMeasurable).trans
        (proj_noise u e s ha)
  simp_rw [SharedNoise.correlated, inner_add_right, real_inner_smul_right]
  rw [integral_add (hi.const_mul r) (hj.const_mul _), integral_const_mul, integral_const_mul,
    he, fresh_zero u v e s ha, mul_zero, add_zero]

private theorem projected_sub {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → Space n} (hf : MemLp (fun p => proj e s (f p)) 2 μ)
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    (∫ p, ⟪proj e s (f p), proj e s (g p - h p)⟫ ∂μ) =
      (∫ p, ⟪proj e s (f p), g p⟫ ∂μ) - ∫ p, ⟪proj e s (f p), h p⟫ ∂μ := by
  rw [← integral_sub (inner_integrable hf hg) (inner_integrable hf hh)]
  apply integral_congr_ae
  filter_upwards with p
  rw [← proj_symm, proj_idem, inner_sub_right]

private theorem error_identity (ha : 0 < a) (ht0 : 0 < t') {r : ℝ} (hr : r ^ 2 ≤ 1) :
    (∫ z, ⟪proj e s (u.f a z.1.1 z.2.1),
      proj e s (SharedNoise.correlated r z.2 - √t' • v.f t' z.1.2 (SharedNoise.correlated r z.2))⟫
        ∂SharedNoise.law u v) =
    r * (√a * ∑ i ∈ s, u.projected a (e i)) -
      ∫ z, ⟪proj e s (u.f a z.1.1 z.2.1), √t' • v.f t' z.1.2 (SharedNoise.correlated r z.2)⟫
        ∂SharedNoise.law u v := by
  have hf := proj_memLp u e s ha
  have hb : MemLp (fun p => √t' • v.f t' p.1 p.2) 2 v.law := (v.memLp_f ht0).const_smul (√t')
  have hp := u.second_sample v (ρ := r) hr
  let p : SharedNoise.Sample u v → _ := fun z => (z.1.1, z.2.1)
  let q : SharedNoise.Sample u v → _ := fun z => (z.1.2, SharedNoise.correlated r z.2)
  have he := projected_sub e s (μ := SharedNoise.law u v)
    (f := (fun z : (u.W × u.I) × Space n => u.f a z.1 z.2) ∘ p)
    (g := Prod.snd ∘ q)
    (h := (fun z : (v.W × v.I) × Space n => √t' • v.f t' z.1 z.2) ∘ q)
    (hf.comp_measurePreserving (u.first_sample v))
    (v.memLp_noise.comp_measurePreserving hp)
    (hb.comp_measurePreserving hp)
  simp only [Function.comp_def, p, q] at he
  rw [correlated_noise u v e s ha r] at he
  exact he

/-- The estimate before substituting the correlation after heating.
It is enough to control the two sums in the selected directions at
variances a and 1, respectively. -/
theorem estimate (hw : 0 < w) (ht' : w ≤ t') (ht'1 : t' ≤ 1) (ha : 0 < a)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hu : ∑ i ∈ s, u.projected a (e i) ≤ R)
    (hv : ∑ i ∈ s, (1 - v.projected 1 (e i)) ≤ R) :
    |r * (√a * ∑ i ∈ s, u.projected a (e i)) -
      ∫ z, ⟪proj e s (u.f a z.1.1 z.2.1), √t' • v.f t' z.1.2 (SharedNoise.correlated r z.2)⟫
        ∂SharedNoise.law u v| ≤ r * √R * √(R / w) := by
  have ht0 := hw.trans_le ht'
  have hf := proj_memLp u e s ha
  have hb : MemLp (fun p => √t' • v.f t' p.1 p.2) 2 v.law := (v.memLp_f ht0).const_smul (√t')
  have hh : MemLp (fun p => proj e s (p.2 - √t' • v.f t' p.1 p.2)) 2 v.law :=
    (v.memLp_noise.sub hb).continuousLinearMap_comp (proj e s)
  have hc := LinearChaos.sender_contraction u v hr hr1 hf hh (error_centered v e s ht0)
  rw [proj_energy e s u (u.memLp_f ha)] at hc
  rw [error_identity u v e s ha ht0 (show r ^ 2 ≤ 1 by nlinarith only [hr, hr1])] at hc
  exact hc.trans (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) hr.le)
    (sqrt_le_sqrt (projected_error v e s hw ht' ht'1 hv)) (sqrt_nonneg _) (by positivity))

private theorem rescale (hw : 0 < w) (ht : w ≤ t) (ht1 : t ≤ 1) (ha : 1 ≤ a)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hR : 0 ≤ R) :
    0 < ρ * √(t / a) ∧ ρ * √(t / a) < 1 ∧
    ρ * √(t / a) * √a = ρ * √t ∧
    ρ * √(t / a) * √R * √(R / w) ≤ √(1 / w) * R / √a := by
  have ht0 := hw.trans_le ht
  have ha0 := one_pos.trans_le ha
  have hta : √(t / a) ≤ 1 := by
    simpa only [sqrt_one] using sqrt_le_sqrt ((div_le_one ha0).mpr (ht1.trans ha))
  refine ⟨by positivity, (mul_le_of_le_one_right hρ.le hta).trans_lt hρ1, ?_, ?_⟩
  · rw [sqrt_div ht0.le, mul_assoc, div_mul_cancel₀ _ (sqrt_pos.mpr ha0).ne']
  have ht2 : √t ≤ 1 := by simpa only [sqrt_one] using sqrt_le_sqrt ht1
  have hbound : ρ * √(t / a) ≤ 1 / √a := by
    rw [sqrt_div ht0.le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right hρ.le ht2).trans hρ1.le)
      (sqrt_nonneg _)
  calc
    _ ≤ 1 / √a * √R * √(R / w) := by gcongr
    _ = √(1 / w) * R / √a := by
      rw [sqrt_div hR, sqrt_div one_pos.le, sqrt_one,
        show 1 / √a * √R * (√R / √w) = 1 / √w * (√R ^ 2) / √a by ring, sq_sqrt hR]

/-- Pairing after adding noise on the first side to reach variance a.
The starting variances t and t' are both between w and one. -/
theorem pairing_abs (hw : 0 < w) (ht : w ≤ t) (ht1 : t ≤ 1)
    (ht' : w ≤ t') (ht'1 : t' ≤ 1) (ha : 1 ≤ a) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hu : ∑ i ∈ s, u.projected a (e i) ≤ R)
    (hv : ∑ i ∈ s, (1 - v.projected 1 (e i)) ≤ R) :
    |ρ * √t * (∑ i ∈ s, u.projected a (e i)) -
      ∫ z, ⟪proj e s (u.f a z.1.1 z.2.1),
        √t' • v.f t' z.1.2 (SharedNoise.correlated (ρ * √(t / a)) z.2)⟫ ∂SharedNoise.law u v| ≤
      √(1 / w) * R / √a := by
  have hR : 0 ≤ R := (Finset.sum_nonneg fun i _ => u.projected_nonneg a (e i)).trans hu
  obtain ⟨hr, hr1, he, hb⟩ := rescale hw ht ht1 ha hρ hρ1 hR
  have h := estimate u v e s hw ht' ht'1 (one_pos.trans_le ha) hr hr1 hu hv
  rw [← mul_assoc, he] at h
  exact h.trans hb

/-- Lower bound for each of the two score tests in the chain rule. -/
theorem pairing (hw : 0 < w) (ht : w ≤ t) (ht1 : t ≤ 1)
    (ht' : w ≤ t') (ht'1 : t' ≤ 1) (ha : 1 ≤ a) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hu : ∑ i ∈ s, u.projected a (e i) ≤ R)
    (hv : ∑ i ∈ s, (1 - v.projected 1 (e i)) ≤ R) :
    ρ * √t * (∑ i ∈ s, u.projected a (e i)) - √(1 / w) * R / √a ≤
      ∫ z, ⟪proj e s (u.f a z.1.1 z.2.1),
        √t' • v.f t' z.1.2 (SharedNoise.correlated (ρ * √(t / a)) z.2)⟫ ∂SharedNoise.law u v :=
  sub_le_comm.mp (le_trans (le_abs_self _) (pairing_abs u v e s hw ht ht1 ht' ht'1 ha hρ hρ1 hu hv))

end Letters.WarmPair
