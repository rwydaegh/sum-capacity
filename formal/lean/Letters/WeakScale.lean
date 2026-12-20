import Letters.GaussianMoments

/-! Change of scale in the moment inversion. Both signs of the weaker
input are allowed. The asymptotic index may include a unit direction. -/
noncomputable section

namespace Letters.WeakScale
open Filter MeasureTheory ProbabilityTheory Asymptotics ScalarMoments MomentRecovery Real

variable {T Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ] {l : Filter T}
    {N : T → ℝ} {a b : ℝ} {k K : ℕ}

def tol (K : ℕ) (x : ℝ) := (x ^ K) ^ (-(1:ℝ)/5)
def err (K : ℕ) (x : ℝ) := (x ^ K) ^ (-(3:ℝ)/50)

theorem bounded (hN : Tendsto N l atTop) : (fun t => tol K (N t)) =O[l] fun _ => (1:ℝ) := by
  apply IsBigO.of_bound'
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with t ht
  have hn := zero_lt_one.trans_le ht
  rw [tol,Real.norm_of_nonneg (by positivity),norm_one]
  exact rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ ht) (by norm_num)

theorem exponent (hK : 200 ≤ K) {j : ℕ} (hj : j ≤ 2*((K+7)/8)) :
    0 < (K:ℝ)*(7/50) - (j:ℝ)/2 := by
  have h : 25*j < 7*K := by omega
  have h' : (25:ℝ)*j < 7*K := by exact_mod_cast h
  linarith

theorem unscale (hK : 200 ≤ K) {j : ℕ} (hj : j ≤ 2*((K+7)/8))
    (hN : Tendsto N l atTop) {f : T → ℝ}
    (ho : f =O[l] (fun t => tol K (N t))) :
    ∀ᶠ t in l, (√(N t))^j * |f t| ≤ err K (N t) := by
  obtain ⟨C,hC⟩ := ho.bound
  have ht := (tendsto_rpow_atTop (exponent hK hj)).comp hN
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hC,
    ht.eventually (eventually_ge_atTop C)] with t hn hb hc
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by unfold tol; positivity : 0 ≤ tol K (N t))] at hb
  calc
    _ ≤ (√(N t))^j * ((N t)^((K:ℝ)*(7/50) - (j:ℝ)/2)*tol K (N t)) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hc
        (by unfold tol; positivity))) (by positivity)
    _ = _ := by
      rw [err,tol,sqrt_eq_rpow,← rpow_mul_natCast hn.le,← rpow_natCast_mul hn.le,
        ← rpow_natCast_mul hn.le,← rpow_add hn,← rpow_add hn]
      congr 1
      ring

theorem transport {μ : Measure Ω} {Y : Ω → ℝ} {s : ℝ}
    (h : HasLaw (fun ω => s*Y ω) (gaussianReal 0 1) μ) (j : ℕ) :
    s^j * ScalarMoments.moment μ Y j = Truncation.gaussian j := by
  have hm : Measurable (fun z : ℝ => z^j) := by fun_prop
  have hh := h.integral_comp hm.aestronglyMeasurable
  simp only [Function.comp_def,mul_pow,integral_const_mul,GaussianMoments.standard] at hh
  exact hh

theorem weak_input (p : Experiment T Ω a b k) (q : Experiment T Ψ a b k)
    (hK : 200 ≤ K) (hk : k ≤ 2*((K+7)/8)) (hN : Tendsto N l atTop)
    (hab : |a*b| < 1)
    (bx : Bounded l (q.profile q.X) k) (by' : Bounded l (q.profile q.Y) k)
    (bz : Bounded l (p.profile p.Z₁) k)
    (hp : p.profile p.Z₂ = p.profile p.Z₁)
    (hq₁ : q.profile q.Z₁ = p.profile p.Z₁) (hq₂ : q.profile q.Z₂ = p.profile p.Z₁)
    (h₁ : Close l (fun t => tol K (N t)) p.out₁ q.out₁ k)
    (h₂ : Close l (fun t => tol K (N t)) p.out₂ q.out₂ k)
    {σ : T → ℝ} (hs : ∀ t, |σ t| = 1)
    (hy : ∀ᶠ t in l, HasLaw (fun ω => (σ t * √(N t))*q.Y t ω) (gaussianReal 0 1) (q.law t)) :
    ∀ᶠ t in l, ∀ j ≤ k,
      |(∫ ω, ((σ t * √(N t))*p.Y t ω)^j ∂p.law t) - Truncation.gaussian j| ≤
        err K (N t) := by
  have hc := (p.recover_inputs q (bounded hN) hab bx by' bz hp hq₁ hq₂ h₁ h₂).2
  apply (eventually_all_finite (Set.finite_Iic k)).2
  intro j hj
  filter_upwards [hy, unscale hK (le_trans hj hk) hN (hc j hj)] with t ht hu
  rw [← transport ht j]
  simp only [mul_pow,integral_const_mul]
  unfold Experiment.profile ScalarMoments.moment at hu
  unfold ScalarMoments.moment
  rw [← mul_sub,abs_mul,abs_mul,abs_pow,hs,one_pow,one_mul,
    abs_of_nonneg (pow_nonneg (sqrt_nonneg _) _)]
  exact hu

end Letters.WeakScale
