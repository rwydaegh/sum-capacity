import Letters.Posterior
import Letters.Price
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparing two noisy observations

All information and entropy inputs use ordinary nats. Only `F`, the private
advantages and the final bound use doubled units per coordinate.

The analytic hypotheses are separated from the comparison. The one-input
I-MMSE hypothesis is at ordinary precision. The two-input hypothesis concerns
the two partial derivatives at positive precisions. Neither hypothesis gives
the sign of the derivative along the path where one precision decreases.
-/

noncomputable section

namespace Letters.TwoObservations

open MeasureTheory Real Set Price

variable {n : ℕ} {g y : ℝ}

section Marginal

/-- A noise vector and an estimate of it, both on the scale of the
additive noise of variance `v`. The conditioning includes the label. -/
structure Estimate (n : ℕ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  noise : Ω → Fin n → ℝ
  estimate : Ω → Fin n → ℝ

attribute [instance] Estimate.meas

namespace Estimate

variable (e : Estimate n)

def energy (w : e.Ω) := ∑ i, e.noise w i ^ 2
def predicted (w : e.Ω) := ∑ i, e.estimate w i ^ 2
def error (w : e.Ω) := ∑ i, (e.noise w i - e.estimate w i) ^ 2
def cross (w : e.Ω) := ∑ i, (e.noise w i - e.estimate w i) * e.estimate w i

/-- The properties used from standard Gaussian noise and conditional expectation.
The trace of the Fisher matrix is divided by the dimension. -/
structure Moments (v k : ℝ) : Prop where
  noise_energy : ∫ w, e.energy w ∂e.law = n * v
  orthogonal : ∫ w, e.cross w ∂e.law = 0
  fisher : ∫ w, e.predicted w ∂e.law = n * v ^ 2 * k
  error_int : Integrable e.error e.law
  predicted_int : Integrable e.predicted e.law
  cross_int : Integrable e.cross e.law

theorem error_identity {v k : ℝ} (h : e.Moments v k) :
    ∫ w, e.error w ∂e.law = (n : ℝ) * v * (1 - v * k) := by
  have he : e.energy = fun w => e.error w + e.predicted w + 2 * e.cross w := by
    funext w
    simp only [energy, error, predicted, cross, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have henergy := h.noise_energy
  rw [he, integral_add (h.error_int.fun_add h.predicted_int) (h.cross_int.const_mul 2),
    integral_add h.error_int h.predicted_int, integral_const_mul, h.orthogonal,
    h.fisher] at henergy
  linarith only [henergy]

theorem error_nonneg : 0 ≤ ∫ w, e.error w ∂e.law :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end Estimate

/-- `info` is information at signal precision, `K` is normalized Fisher
trace at noise variance. I-MMSE uses the signal error, equal up to sign
to the additive noise error. -/
structure Profile (n : ℕ) where
  info : ℝ → ℝ
  K : ℝ → ℝ
  immse : ∀ v : ℝ, 0 < v → ∃ e : Estimate n, e.Moments v (K v) ∧
    HasDerivAt info ((∫ w, e.error w ∂e.law) / 2) v⁻¹

def F (p : Profile n) (t : ℝ) := 2 / (n : ℝ) * p.info (exp t)

def q (p₁ p₂ : Profile n) (s : ℝ) :=
  exp s * p₁.K (exp s) + exp s * p₂.K (exp s) - 1

/-- The change from precision to log precision and the sign needed
for integrability follow from the same I-MMSE input. -/
theorem derivative (hn : 0 < (n : ℝ)) (p : Profile n) (t : ℝ) :
    HasDerivAt (F p) (1 - exp (-t) * p.K (exp (-t))) t ∧
      0 ≤ 1 - exp (-t) * p.K (exp (-t)) := by
  obtain ⟨e, he, hd⟩ := p.immse (exp (-t)) (exp_pos _)
  rw [← exp_neg, neg_neg, e.error_identity he] at hd
  have ha := e.error_nonneg
  rw [e.error_identity he] at ha
  refine ⟨?_, nonneg_of_mul_nonneg_right ha (mul_pos hn (exp_pos _))⟩
  have h := (hd.comp t (Real.hasDerivAt_exp t)).const_mul (2 / (n : ℝ))
  convert! h using 1
  rw [exp_neg]
  field_simp

/-- Integrability follows from the sign of the derivative. No continuity
or monotonicity assumption on either Fisher trace is required. -/
theorem integral_identity (hn : 0 < (n : ℝ)) (p₁ p₂ : Profile n) (b : ℝ) :
    IntervalIntegrable (q p₁ p₂) volume 0 b ∧
    F p₁ (-b) - F p₁ 0 + (F p₂ (-b) - F p₂ 0) =
      -b + ∫ s in (0 : ℝ)..b, q p₁ p₂ s := by
  let H := fun s : ℝ => -(F p₁ (-s) + F p₂ (-s))
  have hd (s : ℝ) : HasDerivAt H (1 - q p₁ p₂ s) s ∧ 0 ≤ 1 - q p₁ p₂ s := by
    obtain ⟨h₁, h₁'⟩ := derivative hn p₁ (-s)
    obtain ⟨h₂, h₂'⟩ := derivative hn p₂ (-s)
    simp only [neg_neg] at h₁ h₂ h₁' h₂'
    unfold q
    refine ⟨?_, by linarith only [h₁', h₂']⟩
    convert! ((h₁.add h₂).comp s (hasDerivAt_id' s).neg).neg using 1
    ring
  have hm : Monotone H := monotone_of_deriv_nonneg
    (fun s => (hd s).1.differentiableAt) fun s => by rw [(hd s).1.deriv]; exact (hd s).2
  have hi := (hm.monotoneOn (uIcc 0 b)).intervalIntegrable_deriv
  have he : q p₁ p₂ = fun s => 1 - deriv H s := by
    funext s
    rw [(hd s).1.deriv]
    ring
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (hd s).1.differentiableAt.hasDerivAt) hi
  rw [he]
  refine ⟨intervalIntegrable_const.sub hi, ?_⟩
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi, hf,
    intervalIntegral.integral_const, smul_eq_mul]
  simp only [H, neg_zero]
  ring

end Marginal

section Rotation

def c (r : ℝ) := √(1 + r) / √2
def d (r : ℝ) := √(1 - r) / √2

/-- The orthogonal change of coordinates, including its action on the
two columns. At the endpoint the second precision is zero. -/
theorem rotation {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    c r ^ 2 + d r ^ 2 = 1 ∧
    c r * r + d r * √(1 - r ^ 2) = c r ∧
    d r * r - c r * √(1 - r ^ 2) = -d r := by
  have hc : c r ^ 2 = (1 + r) / 2 := by
    rw [c, div_pow, sq_sqrt (by linarith [hr.1]), sq_sqrt (by norm_num)]
  have hd : d r ^ 2 = (1 - r) / 2 := by
    rw [d, div_pow, sq_sqrt (sub_nonneg.mpr hr.2), sq_sqrt (by norm_num)]
  have ht : √(1 - r ^ 2) = 2 * c r * d r := by
    rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, sqrt_mul (by linarith [hr.1])]
    unfold c d
    field_simp
    rw [sq_sqrt (by norm_num)]
  rw [ht]
  refine ⟨by linarith, ?_, ?_⟩
  · linear_combination 2 * c r * hd
  · linear_combination -2 * d r * hc

/-- The rotated observation has independent standard noise components
and signals with precisions `1+r` and `1-r`. The inputs `u,v` are the
observations before rotation. -/
def rotatedLogLike (u v : Fin n → ℝ) (r : ℝ) (A B : Fin n → ℝ) :=
  ∑ i, -((c r * u i + d r * v i - √(1 + r) * ((A i + B i) / √2)) ^ 2 +
    (d r * u i - c r * v i - √(1 - r) * ((A i - B i) / √2)) ^ 2) / 2

theorem rotatedLogLike_eq (u v : Fin n → ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (A B : Fin n → ℝ) :
    rotatedLogLike u v r A B = Posterior.logLike u v r (√(1 - r ^ 2)) A B := by
  obtain ⟨h, hp, hm⟩ := rotation hr
  have isom (a b : ℝ) :
      (c r * a + d r * b) ^ 2 + (d r * a - c r * b) ^ 2 = a ^ 2 + b ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * h
  unfold rotatedLogLike Posterior.logLike
  apply Finset.sum_congr rfl
  intro i _
  have ep : c r * u i + d r * v i - √(1 + r) * ((A i + B i) / √2) =
      c r * (u i - A i - r * B i) + d r * (v i - √(1 - r ^ 2) * B i) := by
    rw [show √(1 + r) * ((A i + B i) / √2) = c r * (A i + B i) by unfold c; ring]
    linear_combination B i * hp
  have em : d r * u i - c r * v i - √(1 - r) * ((A i - B i) / √2) =
      d r * (u i - A i - r * B i) - c r * (v i - √(1 - r ^ 2) * B i) := by
    rw [show √(1 - r) * ((A i - B i) / √2) = d r * (A i - B i) by unfold d; ring]
    linear_combination B i * hm
  rw [ep, em, isom]

end Rotation

section Joint

/-- At fixed labels and observations, enumerate the two positive prior
supports separately. Their sizes may vary with the labels. The codewords
`A` and `B` include the gains and the sign. -/
structure Fiber (n : ℕ) where
  m : ℕ
  k : ℕ
  a : Fin (m + 1) → ℝ
  b : Fin (k + 1) → ℝ
  ha : ∀ i, 0 < a i
  hb : ∀ j, 0 < b j
  A : Fin (m + 1) → Fin n → ℝ
  B : Fin (k + 1) → Fin n → ℝ
  u : Fin n → ℝ
  v : Fin n → ℝ

namespace Fiber

variable (f : Fiber n)

def post (r : ℝ) (i : Fin (f.m + 1)) (j : Fin (f.k + 1)) :=
  let w := fun x y => f.a x * f.b y * exp (rotatedLogLike f.u f.v r (f.A x) (f.B y))
  w i j / ∑ x, ∑ y, w x y

theorem post_eq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    f.post r = Posterior.channelPosterior f.a f.b f.A f.B f.u f.v r (√(1 - r ^ 2)) := by
  funext i j
  simp only [post, Posterior.channelPosterior, rotatedLogLike_eq _ _ hr]

def plus (r : ℝ) :=
  Posterior.mse (f.post r) (fun x y i => (f.A x i + f.B y i) / √2)

def minus (r : ℝ) :=
  Posterior.mse (f.post r) (fun x y i => (f.A x i - f.B y i) / √2)

theorem plus_le_minus {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : f.plus r ≤ f.minus r := by
  have h : (f.plus r - f.minus r) / 2 ≤ 0 := by
    rw [plus, minus, f.post_eq hr]
    exact Posterior.channel_half_mse_nonpos f.ha f.hb f.A f.B f.u f.v (√(1 - r ^ 2)) hr.1
  linarith

/-- Symmetrized relative entropy of the posterior and the product of its
own marginals at this observation. -/
def symm (r : ℝ) :=
  Posterior.kl (f.post r) (Posterior.independent (f.post r)) +
    Posterior.kl (Posterior.independent (f.post r)) (f.post r)

theorem symm_identity {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    f.symm r = -r * ((f.plus r - f.minus r) / 2) := by
  let t := √(1 - r ^ 2)
  have ha := fun i => mul_pos (f.ha i)
    (exp_pos (Posterior.logLike f.u f.v r t (f.A i) 0))
  have hb := fun j => mul_pos (f.hb j)
    (exp_pos (Posterior.logLike f.u f.v r t 0 (f.B j) - Posterior.logLike f.u f.v r t 0 0))
  rw [symm, plus, minus, f.post_eq hr, Posterior.channelPosterior_eq_gibbs,
    Posterior.half_mse_diff (Posterior.gibbs_sum ha hb) f.A f.B]
  exact Posterior.symm_kl_eq_neg_mul_trace (Posterior.gibbs_pos ha hb)
    (Posterior.gibbs_sum ha hb) (Posterior.gibbs_log ha hb)

theorem symm_eq_zero_iff {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    f.symm r = 0 ↔ f.post r = Posterior.independent (f.post r) := by
  let t := √(1 - r ^ 2)
  have ha := fun i => mul_pos (f.ha i)
    (exp_pos (Posterior.logLike f.u f.v r t (f.A i) 0))
  have hb := fun j => mul_pos (f.hb j)
    (exp_pos (Posterior.logLike f.u f.v r t 0 (f.B j) - Posterior.logLike f.u f.v r t 0 0))
  have hp : ∀ i j, 0 < f.post r i j := by
    rw [f.post_eq hr, Posterior.channelPosterior_eq_gibbs]
    exact Posterior.gibbs_pos ha hb
  exact Posterior.symm_kl_eq_zero_iff hp (Posterior.independent_pos hp)

theorem symm_div {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    f.symm r / r = -((f.plus r - f.minus r) / 2) := by
  rw [f.symm_identity ⟨hr.1.le, hr.2.le⟩]
  have hp : 0 < r := hr.1
  field_simp

end Fiber

/-- The probability space carries the labels and the two channel outputs.
The same posterior is used for both precision derivatives. -/
structure Experiment (n : ℕ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  fiber : Ω → Fiber n

attribute [instance] Experiment.meas

def path (J : ℝ × ℝ → ℝ) (r : ℝ) := J (1 + r, 1 - r)

/-- I-MMSE in rotated coordinates with the other observation held fixed. -/
structure Partials (J : ℝ × ℝ → ℝ) (r : ℝ) (e : Experiment n) : Prop where
  plus_int : Integrable (fun w => (e.fiber w).plus r) e.law
  minus_int : Integrable (fun w => (e.fiber w).minus r) e.law
  plus : HasDerivAt (fun s => J (s, 1 - r))
    ((∫ w, (e.fiber w).plus r ∂e.law) / 2) (1 + r)
  minus : HasDerivAt (fun s => J (1 + r, s))
    ((∫ w, (e.fiber w).minus r ∂e.law) / 2) (1 - r)

variable {J : ℝ × ℝ → ℝ} {r : ℝ}

/-- The two partial derivatives determine the derivative along the line
of fixed total precision. -/
theorem path_derivative {a b : ℝ} (hd : DifferentiableAt ℝ J (1 + r, 1 - r))
    (ha : HasDerivAt (fun s => J (s, 1 - r)) a (1 + r))
    (hb : HasDerivAt (fun s => J (1 + r, s)) b (1 - r)) :
    HasDerivAt (path J) (a - b) r := by
  let D := fderiv ℝ J (1 + r, 1 - r)
  have he : HasFDerivAt J D (1 + r, 1 - r) := hd.hasFDerivAt
  have hp : D (1, 0) = a := (he.comp_hasDerivAt_of_eq (1 + r)
    ((hasDerivAt_id' (1 + r)).prodMk (hasDerivAt_const _ (1 - r))) rfl).unique ha
  have hm : D (0, 1) = b := (he.comp_hasDerivAt_of_eq (1 - r)
    ((hasDerivAt_const _ (1 + r)).prodMk (hasDerivAt_id' (1 - r))) rfl).unique hb
  have h : HasDerivAt (fun s : ℝ => (1 + s, 1 - s)) (1, -1) r :=
    ((hasDerivAt_id' r).const_add 1).prodMk ((hasDerivAt_id' r).const_sub 1)
  have hv : ((1, -1) : ℝ × ℝ) = (1, 0) - (0, 1) := by simp
  rw [← hp, ← hm, ← map_sub, ← hv]
  exact he.comp_hasDerivAt_of_eq r h rfl

/-- Continuity covers both endpoints, including zero precision in
the minus channel. No endpoint derivative is assumed. -/
structure JointIMmse (n : ℕ) (J : ℝ × ℝ → ℝ) : Prop where
  continuous : ContinuousOn (path J) (Icc 0 1)
  smooth : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ J (1 + r, 1 - r)
  partials : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ e : Experiment n, Partials J r e

theorem path_antitone (h : JointIMmse n J) : AntitoneOn (path J) (Icc 0 1) := by
  have d (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      DifferentiableAt ℝ (path J) s ∧ deriv (path J) s ≤ 0 := by
    obtain ⟨e, he⟩ := h.partials s hs
    have hd := path_derivative (h.smooth s hs) he.plus he.minus
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right
      (integral_mono he.plus_int he.minus_int fun w => (e.fiber w).plus_le_minus ⟨hs.1.le, hs.2.le⟩)
      (by norm_num))
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) h.continuous
  · rw [interior_Icc]
    exact fun s hs => (d s hs).1.differentiableWithinAt
  · rw [interior_Icc]
    exact fun s hs => (d s hs).2

/-- Expected symmetrized posterior divergence divided by `r`. Choose
any experiment witnessing I-MMSE. Its value below is forced by the
derivative, independently of the choice. Endpoints have measure zero. -/
def posteriorRate (h : JointIMmse n J) (r : ℝ) :=
  if hr : r ∈ Ioo (0 : ℝ) 1 then
    let e := (h.partials r hr).choose
    ∫ w, (e.fiber w).symm r / r ∂e.law
  else 0

/-- Identify the derivative even when several experiments are available. -/
theorem derivative_symm (h : JointIMmse n J) (hr : r ∈ Ioo (0 : ℝ) 1)
    {e : Experiment n} (he : Partials J r e) :
    HasDerivAt (fun s => -path J s) (∫ w, (e.fiber w).symm r / r ∂e.law) r := by
  have hz : (fun w => (e.fiber w).symm r / r) =
      fun w => -(((e.fiber w).plus r - (e.fiber w).minus r) / 2) := by
    funext w
    exact (e.fiber w).symm_div hr
  rw [hz, integral_neg, integral_div, integral_sub he.plus_int he.minus_int]
  convert! (path_derivative (h.smooth r hr) he.plus he.minus).neg using 1
  ring

theorem derivative_rate (h : JointIMmse n J) (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => -path J s) (posteriorRate h r) r := by
  rw [posteriorRate, dite_eq_left hr]
  exact derivative_symm h hr (h.partials r hr).choose_spec

theorem posteriorRate_nonneg (h : JointIMmse n J) (r : ℝ) : 0 ≤ posteriorRate h r := by
  unfold posteriorRate
  split
  next hr =>
    let e := (h.partials r hr).choose
    apply integral_nonneg
    intro w
    have hc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
    change 0 ≤ (e.fiber w).symm r / r
    rw [(e.fiber w).symm_div hr]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((e.fiber w).plus_le_minus hc)) (by norm_num))
  · exact le_rfl

/-- The comparison loss on any closed subinterval, including the two
endpoints, is the integral of a nonnegative expected divergence. -/
theorem posterior_integral (h : JointIMmse n J) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (posteriorRate h) volume a b ∧
    (∫ r in a..b, posteriorRate h r) = path J a - path J b := by
  let f := fun s => -path J s
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have hm : MonotoneOn f (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun _ hx _ hy hxy => neg_le_neg (path_antitone h (hsub hx) (hsub hy) hxy)
  have hd : ∀ s ∈ Ioo a b, HasDerivAt f (posteriorRate h s) s :=
    fun s hs => derivative_rate h ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
  have hi := hm.intervalIntegrable_deriv
  have hi' : IntervalIntegrable (posteriorRate h) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hi ⊢
    exact hi.congr_fun (fun s hs => (hd s hs).deriv) measurableSet_Ioo
  refine ⟨hi', ?_⟩
  have hc : ContinuousOn f (Icc a b) := h.continuous.neg.mono hsub
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi']
  unfold f
  ring

/-- A flat interval forces independence for almost every observation
at *each* interior parameter, in any experiment giving the two I-MMSE
derivatives. No strict positivity at the interval endpoints is needed. -/
theorem independent_of_flat (h : JointIMmse n J) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hf : path J a = path J b) (hr : r ∈ Ioo a b)
    {e : Experiment n} (he : Partials J r e) :
    ∀ᵐ w ∂e.law, (e.fiber w).post r = Posterior.independent ((e.fiber w).post r) := by
  have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩
  have hc : r ∈ Icc (0 : ℝ) 1 := ⟨hr'.1.le, hr'.2.le⟩
  have hab := hr.1.le.trans hr.2.le
  have hd : HasDerivAt (fun s => -path J s) 0 r := by
    apply (hasDerivAt_const r (-path J a)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩
    have h₁ := path_antitone h ⟨ha, hab.trans hb⟩ hs' hs.1.le
    have h₂ := path_antitone h hs' ⟨ha.trans hab, hb⟩ hs.2.le
    exact congrArg Neg.neg (le_antisymm h₁ (hf.trans_le h₂))
  have hz := (derivative_symm h hr' he).unique hd
  have hi : Integrable (fun w => (e.fiber w).symm r / r) e.law := by
    simp_rw [Fiber.symm_div _ hr']
    exact ((he.plus_int.sub he.minus_int).div_const 2).neg
  have hp : 0 ≤ (fun w => (e.fiber w).symm r / r) := by
    intro w
    change 0 ≤ (e.fiber w).symm r / r
    rw [(e.fiber w).symm_div hr']
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((e.fiber w).plus_le_minus hc)) (by norm_num))
  filter_upwards [(integral_eq_zero_iff_of_nonneg hp hi).mp hz] with w hw
  change (e.fiber w).symm r / r = 0 at hw
  exact ((e.fiber w).symm_eq_zero_iff hc).mp
    ((div_eq_zero_iff.mp hw).resolve_right hr'.1.ne')

end Joint

section Range

def x (g y : ℝ) := L g / 2 + y
def z (g y : ℝ) := L g / 2 - y
def initial (g y : ℝ) := exp (-(z g y) / 2)
def target (g y : ℝ) := √(1 - exp (-(x g y)))

theorem initial_sq (g y : ℝ) : initial g y ^ 2 = exp (-(z g y)) := by
  rw [initial, sq, ← exp_add]
  congr 1
  ring

theorem target_gap (hx : 0 ≤ x g y) : 1 - target g y ^ 2 = exp (-(x g y)) := by
  rw [target, sq_sqrt (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx)))]
  ring

theorem center_sq (hg : 0 < g) : exp (-(L g) / 2) ^ 2 = g := by
  rw [sq, ← exp_add, show -(L g) / 2 + -(L g) / 2 = log g by unfold L; ring,
    exp_log hg]

theorem target_le_initial_iff (hx : 0 ≤ x g y) :
    target g y ≤ initial g y ↔
      1 ≤ exp (-(L g) / 2) * (exp y + exp (-y)) := by
  have he : exp (-(L g) / 2) * (exp y + exp (-y)) =
      exp (-(z g y)) + exp (-(x g y)) := by
    rw [mul_add, ← exp_add, ← exp_add]
    unfold z x
    ring_nf
  rw [he, ← sq_le_sq₀ (show 0 ≤ target g y from sqrt_nonneg _)
    (show 0 ≤ initial g y from (exp_pos _).le), initial_sq]
  constructor <;> intro h <;> linarith only [h, target_gap hx]

/-- At the left endpoint the threshold for this comparison is exact. -/
theorem threshold (hg : 0 < g) (hg₁ : g ≤ 1) :
    target g 0 ≤ initial g 0 ↔ 1 / 4 ≤ g := by
  have hx : 0 ≤ x g 0 := by
    unfold x L
    linarith [Real.log_nonpos hg.le hg₁]
  rw [target_le_initial_iff hx, neg_zero, exp_zero]
  have hp := exp_pos (-(L g) / 2)
  constructor <;> intro h <;> nlinarith only [hp, h, center_sq hg]

/-- Closed intervals include the case `g = 1/4` and the singular
appended channel at `y = L/2`. Only the target needs to be invertible. -/
theorem range (hg : 1 / 4 ≤ g) (hy : 0 ≤ y) (hy' : y ≤ L g / 2) :
    target g y ∈ Ico (0 : ℝ) 1 ∧ initial g y ∈ Icc (0 : ℝ) 1 ∧
      target g y ≤ initial g y := by
  have hx : 0 ≤ x g y := by unfold x; linarith
  have hz : 0 ≤ z g y := sub_nonneg.mpr hy'
  have ht := target_gap hx
  refine ⟨⟨sqrt_nonneg _, ?_⟩, ⟨(exp_pos _).le, exp_le_one_iff.mpr (by linarith)⟩, ?_⟩
  · nlinarith only [ht, exp_pos (-(x g y))]
  · rw [target_le_initial_iff hx]
    have hc := center_sq (show 0 < g by linarith)
    have h := exp_pos (-(L g) / 2)
    calc
      _ ≤ exp (-(L g) / 2) * 2 := by nlinarith only [hg, hc, h]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith only [add_one_le_exp y, add_one_le_exp (-y)]) h.le

theorem reduce {J : ℝ × ℝ → ℝ} (h : JointIMmse n J) (hg : 1 / 4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ L g / 2) :
    path J (initial g y) ≤ path J (target g y) := by
  obtain ⟨ht, hi, hle⟩ := range hg hy hy'
  exact path_antitone h ⟨ht.1, ht.2.le⟩ hi hle

end Range

section Inversion

/-- An upper triangular map of two independent standard noises. -/
structure NoiseRows where
  a : ℝ
  b : ℝ
  d : ℝ

namespace NoiseRows

def apply (m : NoiseRows) (u v : ℝ) := (m.a * u + m.b * v, m.d * v)
def var₁ (m : NoiseRows) := m.a ^ 2 + m.b ^ 2
def var₂ (m : NoiseRows) := m.d ^ 2
def cov (m : NoiseRows) := m.b * m.d
def detCov (m : NoiseRows) := m.var₁ * m.var₂ - m.cov ^ 2

end NoiseRows

def t (g y : ℝ) := √(1 - target g y ^ 2)

/-- The inverse includes the undoing of the two gains. -/
def inverse (g y σ : ℝ) : NoiseRows :=
  ⟨initial g y * t g y, -initial g y * target g y, σ * exp y⟩

theorem t_eq (hx : 0 ≤ x g y) : t g y = exp (-(x g y) / 2) := by
  rw [t, target_gap hx, ← Real.sqrt_sq (exp_pos (-(x g y) / 2)).le, sq, ← exp_add,
    show -(x g y) / 2 + -(x g y) / 2 = -(x g y) by ring]

variable {σ : ℝ}

/-- Identity of the two signal coordinates and the transformed noise,
before any entropy calculation. -/
theorem inverse_apply (hx : 0 ≤ x g y) (hs : σ ^ 2 = 1) (a b u v : ℝ) :
    let A := exp (L g / 2) * a
    let B := σ * exp (z g y / 2) * b
    let m := inverse g y σ
    m.apply (A + target g y * B + u) (t g y * B + v) =
      (a + (m.apply u v).1, b + (m.apply u v).2) := by
  have ha : initial g y * t g y * exp (L g / 2) = 1 := by
    rw [initial, t_eq hx, ← exp_add, ← exp_add,
      show -(z g y) / 2 + -(x g y) / 2 + L g / 2 = 0 by unfold z x; ring, exp_zero]
  have hb : σ ^ 2 * exp y * t g y * exp (z g y / 2) = 1 := by
    rw [hs, one_mul, t_eq hx, ← exp_add, ← exp_add,
      show y + -(x g y) / 2 + z g y / 2 = 0 by unfold z x; ring, exp_zero]
  simp only [inverse, NoiseRows.apply, Prod.mk.injEq]
  constructor
  · linear_combination a * ha
  · linear_combination b * hb

/-- In particular, the correlation after dividing by the marginal
standard deviations is `-σ * target g y`. -/
theorem inverse_covariance (hx : 0 ≤ x g y) (hs : σ ^ 2 = 1) :
    let m := inverse g y σ
    m.var₁ = exp (-(z g y)) ∧ m.var₂ = exp (2 * y) ∧
    m.cov = -σ * target g y * initial g y * exp y ∧
    m.detCov = exp (-(z g y)) * exp (2 * y) * exp (-(x g y)) := by
  have ht : t g y ^ 2 + target g y ^ 2 = 1 := by
    rw [t, sq_sqrt (by rw [target_gap hx]; exact (exp_pos _).le)]
    ring
  have hv : (inverse g y σ).var₁ = exp (-(z g y)) := by
    rw [← initial_sq, NoiseRows.var₁, inverse]
    dsimp only
    linear_combination initial g y ^ 2 * ht
  have h₂ : exp (2 * y) = exp y ^ 2 := by rw [two_mul, exp_add, sq]
  have hw : (inverse g y σ).var₂ = exp (2 * y) := by
    simp only [NoiseRows.var₂, inverse, mul_pow, hs, one_mul, h₂]
  have hc : (inverse g y σ).cov = -σ * target g y * initial g y * exp y := by
    unfold NoiseRows.cov inverse
    dsimp only
    ring
  refine ⟨hv, hw, hc, ?_⟩
  dsimp only [NoiseRows.detCov]
  rw [hv, hw, hc, ← target_gap hx]
  simp only [mul_pow, neg_sq, hs, initial_sq, one_mul, h₂]
  ring

end Inversion

section Entropies

/-- Gaussian entropy for `n` independent copies. The input is the determinant
of the covariance per copy. The constant `base` is the entropy at unit
covariance in the relevant dimension. -/
def gaussian (n : ℕ) (base det : ℝ) := base + (n : ℝ) / 2 * log det

/-- The mutual information between the two additive noises in total nats. -/
theorem noise_information (hx : 0 ≤ x g y) {σ : ℝ} (hs : σ ^ 2 = 1) (base : ℝ) :
    let m := inverse g y σ
    gaussian n base m.var₁ + gaussian n base m.var₂ - gaussian n (2 * base) m.detCov =
      (n : ℝ) / 2 * x g y := by
  obtain ⟨h₁, h₂, _, hdet⟩ := inverse_covariance hx hs
  dsimp only [gaussian]
  rw [h₁, h₂, hdet, ← exp_add, ← exp_add, log_exp, log_exp, log_exp]
  ring

/-- The three output entropies include their respective labels. We keep
the three label entropies explicit to account for conditioning. -/
structure Entropies where
  label₁ : ℝ
  label₂ : ℝ
  labels : ℝ
  out₁ : ℝ
  out₂ : ℝ
  outputs : ℝ
  standard : ℝ

def shared (h : Entropies) := h.out₁ + h.out₂ - h.outputs

/-- Entropy identities for an additive channel after the invertible change
of outputs. The two marginal precisions are reciprocal noise variances.
The independence input is only the additivity of label entropy.
The marginal entropies use the independence of the senders. -/
structure Additive (p₁ p₂ : Profile n) (m : NoiseRows) (joint : ℝ) (h : Entropies) : Prop where
  independent : h.labels = h.label₁ + h.label₂
  first : p₁.info m.var₁⁻¹ = h.out₁ - h.label₁ - gaussian n h.standard m.var₁
  second : p₂.info m.var₂⁻¹ = h.out₂ - h.label₂ - gaussian n h.standard m.var₂
  both : joint = h.outputs - h.labels - gaussian n (2 * h.standard) m.detCov

/-- Reassemble the joint information using marginal entropy identities
and the determinant of the actual inverse. -/
theorem joint_information {p₁ p₂ : Profile n} {σ joint : ℝ} {h : Entropies}
    (hx : 0 ≤ x g y) (hs : σ ^ 2 = 1)
    (ha : Additive p₁ p₂ (inverse g y σ) joint h) :
    joint = p₁.info (exp (z g y)) + p₂.info (exp (-(2 * y))) +
      (n : ℝ) / 2 * x g y - shared h := by
  obtain ⟨h₁, h₂, _, _⟩ := inverse_covariance hx hs
  have hf := ha.first
  have hg := ha.second
  rw [show (inverse g y σ).var₁⁻¹ = exp (z g y) by rw [h₁, ← exp_neg, neg_neg]] at hf
  rw [show (inverse g y σ).var₂⁻¹ = exp (-(2 * y)) by rw [h₂, ← exp_neg]] at hg
  rw [hf, hg, ha.both, ha.independent, shared,
    ← noise_information (n := n) hx hs h.standard]
  ring

/-- Precision for the second word given the first. -/
def conditionalPrecision (z r : ℝ) := exp z * (r ^ 2 + √(1 - r ^ 2) ^ 2)

theorem conditionalPrecision_eq (z : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    conditionalPrecision z r = exp z := by
  rw [conditionalPrecision, sq_sqrt (by nlinarith [hr.1, hr.2])]
  ring

/-- Inputs for one ordered pair. `own` is information about the desired
signal at its receiver. `extra` is the conditional information gained by
appending the second output. The chain rule first appends this output,
then adds information about the other word given the desired word. -/
structure Order (pᵢ pⱼ : Profile n) (g y u I : ℝ) where
  σ : ℝ
  sign : σ ^ 2 = 1
  J : ℝ × ℝ → ℝ
  immse : JointIMmse n J
  own : ℝ
  extra : ℝ
  extra_nonneg : 0 ≤ extra
  advantage : u = 2 / (n : ℝ) * (own - pᵢ.info 1)
  chain : path J (initial g y) = own + extra +
    pⱼ.info (conditionalPrecision (z g y) (initial g y))
  entropy : Entropies
  additive : Additive pᵢ pⱼ (inverse g y σ) (path J (target g y)) entropy
  measured : I = shared entropy

variable {p₁ p₂ : Profile n} {u₁ u₂ I₁₂ I₂₁ : ℝ}

/-- The contribution from changing the correlation parameter in one order. -/
def loss (o : Order p₁ p₂ g y u₁ I₁₂) :=
  ∫ r in target g y..initial g y, posteriorRate o.immse r

theorem loss_nonneg (hg : 1 / 4 ≤ g) (hy : 0 ≤ y) (hy' : y ≤ L g / 2)
    (o : Order p₁ p₂ g y u₁ I₁₂) : 0 ≤ loss o :=
  intervalIntegral.integral_nonneg (range hg hy hy').2.2
    (fun r _ => posteriorRate_nonneg o.immse r)

/-- The ordered identity accounts for both sources of slack in nats. -/
theorem ordered_identity (hn : 0 < (n : ℝ)) (hg : 1 / 4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ L g / 2) (o : Order p₁ p₂ g y u₁ I₁₂) :
    u₁ + 2 / (n : ℝ) * (o.extra + loss o) = F p₁ (z g y) - F p₂ (z g y) +
      F p₂ (-(2 * y)) - F p₁ 0 + x g y - 2 / (n : ℝ) * I₁₂ := by
  have hx : 0 ≤ x g y := by unfold x; linarith
  obtain ⟨ht, hi, hle⟩ := range hg hy hy'
  have h : loss o = path o.J (target g y) - path o.J (initial g y) :=
    (posterior_integral o.immse ht.1 hle hi.2).2
  rw [o.chain, conditionalPrecision_eq _ hi, joint_information hx o.sign o.additive] at h
  have hp := congrArg (fun t => 2 / (n : ℝ) * t) h
  have hc : 2 / (n : ℝ) * ((n : ℝ) / 2 * x g y) = x g y := by field_simp
  have hm := congrArg (fun t => 2 / (n : ℝ) * t) o.measured
  simp only [F, exp_zero]
  linarith only [hp, hc, hm, o.advantage]

/-- The bound before the two receiver orders are added. -/
theorem ordered (hn : 0 < (n : ℝ)) (hg : 1 / 4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ L g / 2) (o : Order p₁ p₂ g y u₁ I₁₂) :
    u₁ ≤ F p₁ (z g y) - F p₂ (z g y) +
      F p₂ (-(2 * y)) - F p₁ 0 + x g y - 2 / (n : ℝ) * I₁₂ := by
  rw [← ordered_identity hn hg hy hy' o]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (add_nonneg o.extra_nonneg (loss_nonneg hg hy hy' o)))

/-- Exact slack in the comparison. The four additional quantities are
nonnegative, even at the singular endpoint of the appended channel. -/
theorem comparison_identity (hn : 0 < (n : ℝ)) (hg : 1 / 4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ L g / 2) (a : Order p₁ p₂ g y u₁ I₁₂)
    (b : Order p₂ p₁ g y u₂ I₂₁) :
    2 / (n : ℝ) * (I₁₂ + I₂₁ + a.extra + b.extra + loss a + loss b) =
      L g - u₁ - u₂ + ∫ s in (0 : ℝ)..(2 * y), q p₁ p₂ s := by
  have h₁ := ordered_identity hn hg hy hy' a
  have h₂ := ordered_identity hn hg hy hy' b
  have hi := (integral_identity hn p₁ p₂ (2 * y)).2
  have hx : 2 * x g y - 2 * y = L g := by unfold x; ring
  linarith only [h₁, h₂, hi, hx]

/-- Comparison with the two pairs of noisy observations, strengthened
by retaining the conditional information gained in each order. -/
theorem comparison_with_extra (hn : 0 < (n : ℝ)) (hg : 1 / 4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ L g / 2) (a : Order p₁ p₂ g y u₁ I₁₂)
    (b : Order p₂ p₁ g y u₂ I₂₁) :
    2 / (n : ℝ) * (I₁₂ + I₂₁ + a.extra + b.extra) ≤
      L g - u₁ - u₂ + ∫ s in (0 : ℝ)..(2 * y), q p₁ p₂ s := by
  rw [← comparison_identity hn hg hy hy' a b]
  exact mul_le_mul_of_nonneg_left
    (le_trans (le_add_of_nonneg_right (loss_nonneg hg hy hy' a))
      (le_add_of_nonneg_right (loss_nonneg hg hy hy' b))) (by positivity)

/-- Equation (comparison) in the manuscript. The two observed mutual
informations are in total nats. -/
theorem comparison (hn : 0 < (n : ℝ)) (hg : 1 / 4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ L g / 2) (a : Order p₁ p₂ g y u₁ I₁₂)
    (b : Order p₂ p₁ g y u₂ I₂₁) :
    2 / (n : ℝ) * (I₁₂ + I₂₁) ≤
      L g - u₁ - u₂ + ∫ s in (0 : ℝ)..(2 * y), q p₁ p₂ s := by
  refine le_trans ?_ (comparison_with_extra hn hg hy hy' a b)
  exact mul_le_mul_of_nonneg_left
    (le_trans (le_add_of_nonneg_right a.extra_nonneg) (le_add_of_nonneg_right b.extra_nonneg))
    (by positivity)

/-- Equality in the paper's comparison forces both appended observations
to add zero information. For each order the posterior factorizes along
the entire open interval of the reduction. -/
theorem equality (hn : 0 < (n : ℝ)) (hg : 1 / 4 ≤ g)
    (hy : 0 ≤ y) (hy' : y ≤ L g / 2) (a : Order p₁ p₂ g y u₁ I₁₂)
    (b : Order p₂ p₁ g y u₂ I₂₁)
    (he : 2 / (n : ℝ) * (I₁₂ + I₂₁) =
      L g - u₁ - u₂ + ∫ s in (0 : ℝ)..(2 * y), q p₁ p₂ s) :
    a.extra = 0 ∧ b.extra = 0 ∧
    ∀ J ∈ ({a.J, b.J} : Set (ℝ × ℝ → ℝ)), ∀ r ∈ Ioo (target g y) (initial g y),
      ∀ e : Experiment n, Partials J r e →
        ∀ᵐ w ∂e.law, (e.fiber w).post r = Posterior.independent ((e.fiber w).post r) := by
  have h := mul_left_cancel₀ (show 2 / (n : ℝ) ≠ 0 by positivity)
    (he.trans (comparison_identity hn hg hy hy' a b).symm)
  have ha := loss_nonneg hg hy hy' a
  have hb := loss_nonneg hg hy hy' b
  have h₁ := a.extra_nonneg
  have h₂ := b.extra_nonneg
  refine ⟨by linarith, by linarith, ?_⟩
  obtain ⟨ht, hi, hle⟩ := range hg hy hy'
  intro J hJ r hr e hp
  rcases hJ with rfl | hJ
  · have hz : loss a = 0 := by linarith
    have hf := (posterior_integral a.immse ht.1 hle hi.2).2
    exact independent_of_flat a.immse ht.1 hi.2 (sub_eq_zero.mp (hf.symm.trans hz)) hr hp
  · rw [mem_singleton_iff.mp hJ] at hp
    have hz : loss b = 0 := by linarith
    have hf := (posterior_integral b.immse ht.1 hle hi.2).2
    exact independent_of_flat b.immse ht.1 hi.2 (sub_eq_zero.mp (hf.symm.trans hz)) hr hp

/-- At zero the integral vanishes. This gives both the sign of the
deficit and the budget shared between the two ordered pairs. -/
theorem at_zero (hn : 0 < (n : ℝ)) (hg : 1 / 4 ≤ g) (hg₁ : g ≤ 1)
    (a : Order p₁ p₂ g 0 u₁ I₁₂) (b : Order p₂ p₁ g 0 u₂ I₂₁)
    (ha : 0 ≤ I₁₂) (hb : 0 ≤ I₂₁) :
    0 ≤ L g - u₁ - u₂ ∧ I₁₂ + I₂₁ ≤ (n : ℝ) / 2 * (L g - u₁ - u₂) := by
  have hL : 0 ≤ L g / 2 :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) hg₁)) (by norm_num)
  have h := comparison hn hg le_rfl hL a b
  rw [mul_zero, intervalIntegral.integral_same, add_zero] at h
  refine ⟨le_trans (by positivity) h, ?_⟩
  field_simp at h ⊢
  linarith only [h]

end Entropies

end Letters.TwoObservations
