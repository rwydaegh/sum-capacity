import Letters.WeightedMixture
import Letters.WeightedTransport
import Letters.RestoreShift

/-! Information carried by a linear image of the weaker signal. The
quadratic term keeps the mean squared norm of the score after applying
the adjoint of the map. Only the cost of restoring rare shifts needs
the operator norm bound. -/

noncomputable section

namespace Letters.ShiftLaw

open MeasureTheory Entropy Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F]

/-- The central part and the tail use the same score energy. The
central estimate tests the adjoint score against the input. The tail
estimate uses translation along the image of the input difference. -/
theorem weighted_linear_term (p : Law ι) (x : ι → F) (L : F →L[ℝ] E) (q : Law κ)
    (z : κ → E) {k : ℕ} (h : WeakSignal.Estimates k p.prob x) {b : ℝ} (hb : 0 < b) :
    let e := exp (-(k:ℝ) / 4096)
    let t := image p x L
    (∫ y, dot p (row q z t b) t (score (mix p q) (clouds z t b)) y) ≤
      info p q z t b / b + b * ((1+e+6*√e)/2 * weighted L q z) := by
  let R := √(k:ℝ)/4
  let u := fun i => if R < ‖x i‖ then (0 : F) else x i
  let d := tailResidual R x
  let t := image p x L
  let S := score (mix p q) (clouds z t b)
  let H := liftScore L (mix p q) (clouds z t b)
  let r := row q z t b
  let e := exp (-(k:ℝ) / 4096)
  have he : 0 < e := exp_pos _
  have hr : ∀ i y, 0 < r i y := fun _ _ => pdf_pos _ _ _
  have hu := dot_integrable p q z t b L (center p u)
  have hd := dot_integrable p q z t b L (center p d)
  have hf := lift_weighted L p q z t b
  have hi := kl_integral p q z t b (avg_eq_pdf p q z t b)
  have h₁ := central_bound p u r H hr hb he h.2 hf.1 hf.2 hi.1 hu
  rw [hi.2] at h₁
  have ht := weighted_transport p x L q z b
  have h₂ := dot_center_tail_le p x r H (R := R) hb he hr
    ((le_add_of_nonneg_right (norm_nonneg _)).trans h.1)
    (fun i j => (ht i j).1) (fun i j => (ht i j).2) hf.1 hf.2
  have hx (i : ι) : x i = u i + d i := by
    unfold u d tailResidual
    split <;> simp
  have hx' (i : ι) : center p x i = center p u i + center p d i := by
    unfold center
    simp_rw [hx,smul_add,sum_add_distrib]
    abel
  have heq : dot p r t S = fun y => dot p r (center p u) H y + dot p r (center p d) H y := by
    funext y
    unfold dot
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have he' : ⟪H y,center p x i⟫ = ⟪S y,t i⟫ :=
      ContinuousLinearMap.adjoint_inner_left L _ _
    rw [← he',hx',inner_add_right,mul_add]
  change (∫ y, dot p r t S y) ≤ _
  rw [heq,integral_add hu hd]
  linarith only [h₁,h₂]

/-- Doubled information in the clipped shift after a linear map. -/
theorem weighted_clipped (p : Law ι) (x : ι → F) (L : F →L[ℝ] E) (q : Law κ)
    (z : κ → E) {k K : ℕ} (hK : 4194304 ≤ K) (hk : K ≤ 4*k)
    (h : WeakSignal.Estimates k p.prob x) :
    2 * info p q z (fun i => L (x i)) 1 ≤ (1+1/(K:ℝ)^3) * weighted L q z := by
  let t := image p x L
  let I := info p q z t
  let J := weighted L q z
  let M := (∑ i, p.prob i * ‖t i‖ ^ 2) / 2
  let e := exp (-(k:ℝ)/4096)
  let C := (1+e+6*√e)/2 * J
  have hq : ∀ b : ℝ, 0 < b → I b ≤ M*b^2 := by
    intro b _
    refine (info_quadratic_le p q z t b (mean_image p x L)).trans ?_
    unfold M
    exact le_of_eq (by ring)
  have hc : I 1 ≤ C := by
    apply finite_comparison hq
    intro b s hb hs
    have hl : (∫ y, dot p (row q z t b) t (score (mix p q) (clouds z t b)) y) ≤
        I b / b + b * C := weighted_linear_term p x L q z h hb
    refine (info_increment_le p q z t b s).trans ?_
    unfold M I at *
    linarith only [mul_le_mul_of_nonneg_left hl hs.le]
  have hi : I 1 = info p q z (fun i => L (x i)) 1 := by
    have ht : t = fun i => L (x i) - L (∑ j, p.prob j • x j) := by
      funext i; exact map_sub L _ _
    unfold I
    rw [ht]
    exact info_translate p q z (fun i => L (x i)) (L (∑ j, p.prob j • x j))
  rw [← hi]
  have hj : 0 ≤ J := weighted_nonneg L q z
  have he : e + 6*√e ≤ 1/(K:ℝ)^3 := exponential_error hK hk
  change 2 * I 1 ≤ (1+1/(K:ℝ)^3)*J
  unfold C at hc
  linarith only [hc,mul_le_mul_of_nonneg_right he hj]

/-- Restoring the original shifts affects only the additive error. -/
theorem weighted_raw_bound (p : Law ι) (x v : ι → F) (L : F →L[ℝ] E) (q : Law κ) (z : κ → E)
    {P : ℝ} {k K : ℕ} (hK : 4194304 ≤ K) (hk : K ≤ 4*k) (hP : 2 ≤ P) (hL : ‖L‖ ≤ P)
    (hr : 2 * (P ^ (-0.48 : ℝ) * (2 + ((Module.finrank ℝ E:ℝ)+1)*log P)) ≤ P ^ (-0.15 : ℝ))
    (hc : ∑ i, p.prob i * (if v i ≠ x i then 1 + ‖x i‖^2 else 0) ≤ P ^ (-0.48 : ℝ))
    (h : WeakSignal.Estimates k p.prob v) :
    2 * info p q z (L ∘ x) 1 ≤ (1+1/(K:ℝ)^3) * weighted L q z + P ^ (-0.15 : ℝ) := by
  have hu := weighted_clipped p v L q z hK hk h
  have hh := restore p x v L q z hP hL hc
  change 2 * info p q z (L ∘ v) 1 ≤ _ at hu
  linarith only [hu,hh,hr]

open Comparison ClippedChannel Filter

/-- The output tests give a common threshold for all linear maps of
norm at most P and all finite mixtures with unit Gaussian component
covariance. The leading term retains the full dependence on the map. -/
theorem weighted_from_outputs {T Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [BorelSpace F]
    {l : Filter T} {a b : ℝ} {K : ℕ}
    (D : T → State F Ω K a b)
    (hK : 4194304 ≤ K) (hd : 128*Module.finrank ℝ F ≤ K)
    (hg : 1/4 ≤ a^2) (ha : a^2 < 1) (hb : b^2 < 1)
    (hn : Tendsto (fun t => ((D t).n:ℝ)) l atTop)
    {σ : T → ℝ} (hs : ∀ t, |σ t| = 1)
    {α : T → Type*} [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, MeasurableSingletonClass (α t)]
    (I : ∀ t, Ω → α t) (B : ∀ t, α t → F)
    (mI : ∀ t, Measurable (I t))
    (hB : ∀ t, ∀ᵐ ω ∂(D t).law, (D t).B ω = B t (I t ω)) :
    ∀ᶠ t in l, ∀ (L : F →L[ℝ] E), ‖L‖ ≤ P K (D t).n →
      ∀ (β : Type*) [Fintype β] (q : Law β) (z : β → E),
        let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
          fun _ => measureReal_nonneg,by simp⟩
        2 * info p q z (fun i => L ((σ t / √(Q K (D t).n)) • B t i)) 1 ≤
          (1+1/(K:ℝ)^3) * weighted L q z + P K (D t).n ^ (-0.15 : ℝ) := by
  have hh := State.inside_from_outputs D (by omega) hd hg ha hb hn hs I B mI hB
  have hp : Tendsto (fun t => P K (D t).n) l atTop :=
    (tendsto_pow_atTop (by omega : K ≠ 0)).comp hn
  filter_upwards [hh,hp.eventually (eventually_ge_atTop 2),
    hp.eventually (error_rate (Module.finrank ℝ E))] with t ht he hr
  intro L hL β _ q z
  let p : Law (α t) := ⟨fun i => ((D t).law.map (I t)).real {i},
    fun _ => measureReal_nonneg,by simp⟩
  have hc := (D t).finite_cost (hs t) (by omega) (by omega) hg ha (I t) (B t) (mI t) (hB t)
  have hu := weighted_raw_bound p (fun i => (D t).original (σ t) (B t i))
    (fun i => (D t).atom (σ t) (B t i)) L q z hK (k := 2*((K+7)/8)) (by omega)
      he hL hr hc ht
  simp only [Function.comp_def,(D t).original_eq (by omega : 0 < K)] at hu
  exact hu

end Letters.ShiftLaw
