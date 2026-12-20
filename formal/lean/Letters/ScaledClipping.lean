import Letters.ScaledRegime
import Letters.ChannelClipping
import Letters.GaussianInputs
import Letters.SenderChannel

/-! A common increase in both power budgets. Scaling the signals down
and restoring unit noise is a stochastic transformation of the original
output. It takes the budget Gaussian to the smaller budget Gaussian. -/

noncomputable section

namespace Letters.Channel

open MeasureTheory ProbabilityTheory InformationTheory Real GaussianList
open scoped ENNReal ProbabilityTheory

variable {n K N : ℕ} {a b g l : ℝ}

/-- Rescaling the signal leaves the underlying sample space and label
unchanged. -/
def Input.scaled (x : Input n) (c : ℝ) : Input n :=
  { x with
    X := fun w => c • x.X w
    measurable_X := x.measurable_X.const_smul c
    energy := by
      simp only [norm_smul, mul_pow]
      exact x.energy.const_mul _ }

theorem Input.scaled_finite (x : Input n) (c : ℝ) (hx : (Set.range x.X).Finite) :
    (Set.range (x.scaled c).X).Finite := by
  exact (hx.image (fun z => c • z)).subset fun _ ⟨w, hw⟩ =>
    ⟨x.X w, ⟨w, rfl⟩, hw⟩

theorem Input.scaled_centered (x : Input n) (c : ℝ) (hx : (∫ w, x.X w ∂x.μ) = 0) :
    (∫ w, (x.scaled c).X w ∂(x.scaled c).μ) = 0 := by
  change (∫ w, c • x.X w ∂x.μ) = 0
  rw [integral_smul, hx, smul_zero]

open Entropy ShiftLaw Comparison in
/-- Keep the original sender's alphabet and probabilities. Only the
vectors inside the information functional change units. -/
def ScaledShiftEstimate (a l : ℝ) (K N : ℕ) (u : Sender n) : Prop :=
  let p := u.marginal
  ∀ σ : ℝ, |σ| = 1 → ∀ k : Fin (n + 1),
    ∀ (U : Space n ≃ₗᵢ[ℝ] WithLp 2 (Space (n - k.val) × Space k.val)),
    ∀ (s : ℝ), 1 ≤ s → ∀ (W β : Type) [Fintype W] [Fintype β]
      (r : Law W) (q : W → Law β) (v : W → β → Space n),
      let z := fun i => (σ * a^2) • ((√l)⁻¹ • u.X i)
      let J := ∑ w, r.prob w * projectedFisher U s (q w) (v w)
      let ell := a^2 * Q K N * J / n
      2 / (n : ℝ) * (∑ w, r.prob w * observedInfo U s p z (q w) (v w)) ≤
        a^2 * (1+1/(K:ℝ)^3) * ell + P K N ^ (-0.15 : ℝ) / n

section Degrade

open GaussianInputs

variable {c V : ℝ}

private def degrade (c : ℝ) (z : Space n × Space n) :=
  c • z.1 + √(1 - c ^ 2) • z.2

private theorem degrade_meas (c : ℝ) : Measurable (degrade (n := n) c) :=
  (measurable_fst.const_smul c).add (measurable_snd.const_smul (√(1 - c ^ 2)))

private theorem normal_one (n : ℕ) : normal n 1 = stdGaussian (Space n) := by
  simp [normal]

private theorem degrade_normal (hc : c ^ 2 ≤ 1) (hV : 0 ≤ V) :
    ((normal n V).prod (stdGaussian (Space n))).map (degrade c) =
      normal n (c ^ 2 * V + (1 - c ^ 2)) := by
  have hm : MeasurePreserving (Prod.map (fun x : Space n => c • x) id)
      ((normal n V).prod (stdGaussian (Space n))) ((normal n (c ^ 2 * V)).prod (normal n 1)) := by
    refine ⟨(measurable_id.const_smul c).prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ (scale c hV).measurable measurable_id,
      Measure.map_id, (scale c hV).map_eq, normal_one]
  have h := (mix_law (√(1 - c ^ 2)) (mul_nonneg (sq_nonneg c) hV) zero_le_one).comp hm
  rw [sq_sqrt (sub_nonneg.mpr hc), mul_one] at h
  exact h.map_eq

private theorem degrade_noise (hc : c ^ 2 ≤ 1) :
    ((stdGaussian (Space n)).prod (stdGaussian (Space n))).map (degrade c) =
      stdGaussian (Space n) := by
  have h := degrade_normal (n := n) hc zero_le_one
  rw [mul_one, add_sub_cancel, normal_one] at h
  exact h

private theorem degrade_kl (μ ν : Measure (Space n)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) :
    klDiv ((μ.prod (stdGaussian (Space n))).map (degrade c))
      ((ν.prod (stdGaussian (Space n))).map (degrade c)) ≤ klDiv μ ν := by
  refine (klDiv_map_le _ _ (degrade_meas c)).trans_eq ?_
  simpa only [Measure.compProd_const] using
    klDiv_compProd_left μ ν (Kernel.const (Space n) (stdGaussian (Space n)))

private theorem degrade_law (hc : c ^ 2 ≤ 1) (a : ℝ) (x y : Input n) :
    ((OutputDivergence.law a x y).prod (stdGaussian (Space n))).map (degrade c) =
      OutputDivergence.law a (x.scaled c) (y.scaled c) := by
  let Ω := x.Ω × y.Ω
  let μ := x.μ.prod y.μ
  let γ := stdGaussian (Space n)
  let f := fun w : Ω × Space n => x.X w.1.1 + a • y.X w.1.2 + w.2
  let g := fun w : Ω × Space n => c • x.X w.1.1 + a • c • y.X w.1.2 + w.2
  have hx : Measurable (fun w : Ω × Space n => x.X w.1.1) :=
    (x.measurable_X.comp measurable_fst).comp measurable_fst
  have hy : Measurable (fun w : Ω × Space n => y.X w.1.2) :=
    (y.measurable_X.comp measurable_snd).comp measurable_fst
  have hf : Measurable f := (hx.add (hy.const_smul a)).add measurable_snd
  have hg : Measurable g :=
    ((hx.const_smul c).add ((hy.const_smul c).const_smul a)).add measurable_snd
  have hm := degrade_meas (n := n) c
  change (((μ.prod γ).map f).prod γ).map (degrade c) = (μ.prod γ).map g
  calc
    _ = (((μ.prod γ).prod γ).map (Prod.map f id)).map (degrade c) := by
      rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
    _ = ((μ.prod (γ.prod γ)).map (Prod.map id (degrade c))).map g := by
      rw [← Measure.prodAssoc_prod, Measure.map_map hm (hf.prodMap measurable_id),
        Measure.map_map hg (measurable_id.prodMap hm),
        Measure.map_map (hg.comp (measurable_id.prodMap hm)) MeasurableEquiv.prodAssoc.measurable]
      congr 1
      funext w
      change c • (x.X w.1.1.1 + a • y.X w.1.1.2 + w.1.2) + √(1 - c ^ 2) • w.2 =
        c • x.X w.1.1.1 + a • c • y.X w.1.1.2 + (c • w.1.2 + √(1 - c ^ 2) • w.2)
      simp only [smul_add, smul_comm c a, add_assoc]
    _ = _ := by
      rw [← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, degrade_noise hc]

/-- Restoring unit noise after scaling by c decreases relative entropy
when the reference signal power is scaled by the same factor squared. -/
theorem scaled_output_kl (a : ℝ) (x y : Input n) (hc : c ^ 2 ≤ 1) (hV : 0 ≤ V) :
    klDiv (OutputDivergence.law a (x.scaled c) (y.scaled c))
      (gaussian (Space n) (1 + c ^ 2 * V)) ≤
    klDiv (OutputDivergence.law a x y) (gaussian (Space n) (1 + V)) := by
  have he : 0 < 1 + V := by positivity
  have he' : 0 < 1 + c ^ 2 * V := by positivity
  rw [gaussian_eq_map _ he, gaussian_eq_map _ he']
  change klDiv _ (normal n (1 + c ^ 2 * V)) ≤ klDiv _ (normal n (1 + V))
  have h := degrade_kl (OutputDivergence.law a x y) (normal n (1 + V)) c
  rw [degrade_law hc, degrade_normal hc he.le,
    show c ^ 2 * (1 + V) + (1 - c ^ 2) = 1 + c ^ 2 * V by ring] at h
  exact h

private theorem scaled_budget_kl (a : ℝ) (x y : Input n) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 1 ≤ l) :
    klDiv (OutputDivergence.law a (x.scaled (√l)⁻¹) (y.scaled (√l)⁻¹))
      (gaussian (Space n) (1 + p + a ^ 2 * q)) ≤
    klDiv (OutputDivergence.law a x y) (gaussian (Space n) (1 + l * p + a ^ 2 * (l * q))) := by
  have hl' := zero_lt_one.trans_le hl
  have hc : ((√l)⁻¹) ^ 2 ≤ 1 := by
    rw [inv_pow, sq_sqrt hl'.le]
    exact inv_le_one_of_one_le₀ hl
  have h := scaled_output_kl a x y hc (V := l * p + a ^ 2 * (l * q)) (by positivity)
  rw [inv_pow, sq_sqrt hl'.le,
    show l⁻¹ * (l * p + a ^ 2 * (l * q)) = p + a ^ 2 * q by field_simp,
    ← add_assoc, ← add_assoc] at h
  exact h

/-- Only the lower bound on the common factor is required here. The
large-budget divergence threshold is the stronger of the two. -/
theorem OutputBounds.scale_down {p q : ℝ} {x y : Input n}
    (h : OutputBounds a b (l * p) (l * q) x y) (hl : 1 ≤ l) (hp : 0 < p) (hq : 0 < q) :
    OutputBounds a b p q (x.scaled (√l)⁻¹) (y.scaled (√l)⁻¹) := by
  have ht := ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos hp
    (le_mul_of_one_le_left hp.le hl) (show (-1 / 2 : ℝ) ≤ 0 by norm_num))
  exact ⟨(scaled_budget_kl a x y hp.le hq.le hl).trans (h.first.trans ht),
    (scaled_budget_kl b y x hq.le hp.le hl).trans (h.second.trans ht)⟩

end Degrade

section Shift

open ShiftLaw Entropy Filter Comparison

variable {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] {m k : ℕ}

/-- The observation test uses the distribution of the shift, so repeated
atoms and the choice of finite indexing have no effect. -/
theorem observedInfo_congr (U : Space n ≃ₗᵢ[ℝ] WithLp 2 (Space m × Space k))
    (s : ℝ) (p : Law ι) (x : ι → Space n) (p' : Law ι') (x' : ι' → Space n)
    (q : Law κ) (v : κ → Space n)
    (h : ∀ f : Space n → ℝ,
      (∑ i, p.prob i * f (x i)) = ∑ i, p'.prob i * f (x' i)) :
    observedInfo U s p x q v = observedInfo U s p' x' q v := by
  unfold observedInfo
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  unfold scaledInfo
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  let r := sideWeights s q (inactive U ∘ v) y
  let A := fun u => scaledPdf s r (active U ∘ v) (z - active U u)
  change (∑ i, p.prob i * A (x i) *
      (log (A (x i)) - log (∑ j, p.prob j * A (x j)))) =
    ∑ i, p'.prob i * A (x' i) * (log (A (x' i)) - log (∑ j, p'.prob j * A (x' j)))
  simp_rw [mul_assoc, h A]
  exact h (fun u => A u * (log (A u) - log (∑ j, p'.prob j * A (x' j))))

/-- Return to the sender's original alphabet, retaining the scale in
the displacement vectors. -/
theorem ShiftEstimate.to_sender (y : Input n) (hy : (Set.range y.X).Finite)
    (hv : (Set.range y.label).Finite)
    (h : ShiftEstimate a K N (y.scaled (√l)⁻¹) (y.scaled_finite (√l)⁻¹ hy)) :
    ScaledShiftEstimate a l K N (y.sender hy hv) := by
  let c := (√l)⁻¹
  let Y := y.scaled c
  have hf : (Set.range Y.X).Finite := y.scaled_finite c hy
  let _ := (y.scaled_finite (√l)⁻¹ hy).fintype
  have hv' : (Set.range Y.label).Finite := hv
  intro σ hσ k U s hs W β _ _ r q v
  have hh := h σ hσ k U s hs W β r q v
  dsimp only at hh ⊢
  refine Eq.trans_le ?_ hh
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  apply observedInfo_congr
  intro f
  have h₁ := sender_expectation y hy hv (fun z => f ((σ * a ^ 2) • c • z))
  have h₂ := sender_expectation Y hf hv' (fun z => f ((σ * a ^ 2) • z))
  dsimp only at h₂
  rw [sender_marginal Y hf hv'] at h₂
  exact h₁.trans h₂.symm

open Letters.Localization Sharp Price

/-- At the larger budgets the losses and covariance bound use the actual
powers. Scaling the signals down gives the shift test at the base powers.
One threshold works for every factor in the closed interval. -/
theorem scaled_high_price_shift_input {d : ℕ} {g η : ℝ} (hK : 4194304 ≤ K) (hd : 128 * d ≤ K)
    (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hη : 0 ≤ η) :
    ∀ᶠ N : ℕ in atTop, ∀ l : ℝ, 1 ≤ l → l ≤ 2 → ∀ n : ℕ, 0 < n → n ≤ d → ∀ x y : Input n,
      (∫ w, x.X w ∂x.μ) = 0 → (∫ w, y.X w ∂y.μ) = 0 →
      ∀ hy : (Set.range y.X).Finite,
        let p := l * P K N
        let q := l * Q K N
        let r := rows a b x y
        0 ≤ OutputDivergence.gap g a b x y →
        Λ g p q x.power y.power - 5 * C g / p ≤ F g η q r.S r.T r.D →
        OutputDivergence.loss a x y (B₁ g p q) + OutputDivergence.loss b y x (B₂ g p q) +
            OutputDivergence.gap g a b x y ≤ lossCoeff g η * Real.log p / q ∧
        OutputBounds a b p q x y ∧
        ‖p⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ +
          ‖q⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ p ^ (-(9:ℝ) / 20) ∧
        ShiftEstimate a K N (y.scaled (√l)⁻¹) (y.scaled_finite (√l)⁻¹ hy) := by
  have hs := eventually_all.mpr fun i : Fin (d + 1) =>
    shift_from_channel (n := i.val) hK (by omega) (hg.trans_eq ha.symm)
      (ha.trans_lt hg1) (hb.trans_lt hg1)
  have hg' : 0 < g := lt_of_lt_of_le (by norm_num) hg
  filter_upwards [hs, eventually_scaled_regime (g := g) η (show 60 ≤ K by omega),
    eventually_gt_atTop 0] with N hu hr hN
  intro l hl hl2 n hn hnd x y hx hy hf p q r hΔ hh
  have hp : 0 < P K N := by unfold P; positivity
  have hq : 0 < Q K N := by unfold Q; positivity
  obtain ⟨hloss, ho, hv⟩ := localize hn (show n ≤ K by omega) ha hb hg' hg1 hη
    (hr l hl hl2) x y hx hy hΔ hh
  exact ⟨hloss, ho, hv, hu ⟨n, by omega⟩ _ _ (x.scaled_centered _ hx)
    (y.scaled_centered _ hy) (y.scaled_finite _ hf) (ho.scale_down hl hp hq)⟩

/-- The same estimate with the original finite sender as the shift law.
This form keeps its labels and signal indices available for the other
information estimates. -/
theorem scaled_high_price_shift {d : ℕ} {g η : ℝ} (hK : 4194304 ≤ K) (hd : 128 * d ≤ K)
    (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 1 / 4 ≤ g) (hg1 : g < 1) (hη : 0 ≤ η) :
    ∀ᶠ N : ℕ in atTop, ∀ l : ℝ, 1 ≤ l → l ≤ 2 → ∀ n : ℕ, 0 < n → n ≤ d → ∀ x y : Input n,
      (∫ w, x.X w ∂x.μ) = 0 → (∫ w, y.X w ∂y.μ) = 0 →
      ∀ hy : (Set.range y.X).Finite, ∀ hv : (Set.range y.label).Finite,
        let p := l * P K N
        let q := l * Q K N
        let r := rows a b x y
        0 ≤ OutputDivergence.gap g a b x y →
        Λ g p q x.power y.power - 5 * C g / p ≤ F g η q r.S r.T r.D →
        OutputDivergence.loss a x y (B₁ g p q) + OutputDivergence.loss b y x (B₂ g p q) +
            OutputDivergence.gap g a b x y ≤ lossCoeff g η * Real.log p / q ∧
        OutputBounds a b p q x y ∧
        ‖p⁻¹ • x.covariance - ContinuousLinearMap.id ℝ (Space n)‖ +
          ‖q⁻¹ • y.covariance - ContinuousLinearMap.id ℝ (Space n)‖ ≤ p ^ (-(9:ℝ) / 20) ∧
        ScaledShiftEstimate a l K N (y.sender hy hv) := by
  filter_upwards [scaled_high_price_shift_input hK hd ha hb hg hg1 hη] with N h
  intro l hl hl2 n hn hnd x y hx hy hf hv p q r hΔ hh
  obtain ⟨hloss, ho, hc, hshift⟩ := h l hl hl2 n hn hnd x y hx hy hf hΔ hh
  exact ⟨hloss, ho, hc, ShiftEstimate.to_sender y hf hv hshift⟩

end Shift

end Letters.Channel
