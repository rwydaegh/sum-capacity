import Six.Implicit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The two private schemes have one common tangent at positive powers.
We use p as parameter for uniqueness, and w = √g (1+p) near g = 0. -/

noncomputable section

namespace Six

open Real Filter Topology Set

/-- The two stationary powers, at equal price. The scaled budgets per
sender at the contacts are g p and s/2. -/
structure LowContact (g α p s : ℝ) : Prop where
  slope_pos : 0 < α
  private_pos : 0 < p
  single_pos : 0 < s
  stationary : α*g*((1+g)*p+g)*(1+p) = 1
  single : s = 1/α-g^2
  price : WL g α p = solo g α s
  ordered : g*p < s/2

namespace LowContact

variable {g α p s : ℝ}

/-- The reciprocal slope. -/
def den (g p : ℝ) := g*((1+g)*p+g)*(1+p)

def gap (g p : ℝ) := 2*log (((1+g)*p+g)/(1+p)) - log (den g p)
  + 1 - (g^2+2*g*p)/den g p

lemma den_pos (hg : 0 < g) (hp : 0 ≤ p) : 0 < den g p := by
  unfold den
  positivity

lemma den_sub (g p : ℝ) :
    den g p - g^2 - 2*g*p = g*p*((1+g)*p-1+2*g) := by
  unfold den
  ring

lemma slope_eq (hg : 0 < g) (hp : 0 ≤ p)
    (h : α*g*((1+g)*p+g)*(1+p) = 1) : α = (den g p)⁻¹ := by
  rw [← one_div, eq_div_iff (den_pos hg hp).ne']
  unfold den
  linear_combination h

lemma price_gap (hg : 0 < g) (hp : 0 ≤ p) :
    WL g (den g p)⁻¹ p - solo g (den g p)⁻¹ (den g p - g^2) = gap g p := by
  unfold WL solo gap
  rw [sub_add_cancel]
  have h := (den_pos hg hp).ne'
  field_simp
  ring

lemma hasDerivAt_gap (hg : 0 < g) (hp : 0 ≤ p) :
    HasDerivAt (gap g)
      ((g*((1+g)*(1+p)+((1+g)*p+g))) * (g^2+2*g*p-den g p) / den g p^2) p := by
  have hd := (den_pos hg hp).ne'
  have hc : 1 + p ≠ 0 := by positivity
  have hk : (1+g)*p+g ≠ 0 := by positivity
  have hp' := hasDerivAt_id' p
  have hK := (hp'.const_mul (1+g)).add_const g
  have hC := hp'.const_add 1
  have hD : HasDerivAt (den g) (g*((1+g)*(1+p)+((1+g)*p+g))) p := by
    convert (hK.const_mul g).mul hC using 1
    · rfl
    · ring
  have hQ : HasDerivAt (fun x => log (((1+g)*x+g)/(1+x))) (g/den g p) p := by
    convert ((hK.div hC hc).log (div_ne_zero hk hc)) using 1
    simp only [Pi.div_apply]
    unfold den
    field_simp
    ring
  have hU := (hp'.const_mul (2*g)).const_add (g^2)
  convert (((hQ.const_mul 2).sub (hD.log hd)).add_const 1).sub (hU.div hD hd) using 1
  · rfl
  · field_simp
    ring

lemma gap_zero (hg : 0 < g) : gap g 0 = 0 := by
  have he : den g 0 = g^2 := by unfold den; ring
  simp only [gap, he, mul_zero, zero_add, add_zero, div_one, log_pow,
    div_self (pow_ne_zero 2 hg.ne')]
  norm_num

lemma gap_continuousOn (hg : 0 < g) : ContinuousOn (gap g) (Ici 0) :=
  fun _ hp => (hasDerivAt_gap hg hp).continuousAt.continuousWithinAt

/-- After the maximum of the price difference, its zero is unique. -/
lemma gap_antitone (hg : 0 < g) (hg' : g < 1 / 2) :
    StrictAntiOn (gap g) (Ici ((1-2*g)/(1+g))) := by
  have hh : 0 ≤ (1-2*g)/(1+g) := div_nonneg (by linarith) (by positivity)
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    ((gap_continuousOn hg).mono (Ici_subset_Ici.mpr hh)) ?_
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  have hp := hh.trans_lt hx
  rw [(hasDerivAt_gap hg hp.le).deriv]
  have hi : 0 < (1+g)*x-1+2*g := by
    linarith only [(div_lt_iff₀ (by positivity : 0 < 1+g)).mp hx]
  have h := mul_pos (mul_pos hg hp) hi
  rw [← den_sub] at h
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
    (pow_pos (den_pos hg hp.le) _)

lemma gap_monotone (hg : 0 < g) :
    StrictMonoOn (gap g) (Icc 0 ((1-2*g)/(1+g))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((gap_continuousOn hg).mono Icc_subset_Ici_self) ?_
  intro x hx
  rw [interior_Icc, mem_Ioo] at hx
  have hp := hx.1
  rw [(hasDerivAt_gap hg hp.le).deriv]
  have hi : (1+g)*x-1+2*g < 0 := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 1+g)).mp hx.2]
  have h := mul_neg_of_pos_of_neg (mul_pos hg hp) hi
  rw [← den_sub] at h
  exact div_pos (mul_pos (by positivity) (by linarith)) (pow_pos (den_pos hg hp.le) _)

lemma after_peak (hg : 0 < g) (hp : 0 < p) (h : gap g p = 0) :
    (1-2*g)/(1+g) < p := by
  by_contra! hle
  have hh := gap_monotone hg (left_mem_Icc.mpr (hp.le.trans hle)) ⟨hp.le, hle⟩ hp
  rw [h, gap_zero hg] at hh
  exact lt_irrefl _ hh

lemma of_gap (hg : 0 < g) (hp : 0 < p) (h : gap g p = 0) :
    LowContact g (den g p)⁻¹ p (den g p-g^2) := by
  have hd := den_pos hg hp.le
  have hcut := (div_lt_iff₀ (by positivity : 0 < 1+g)).mp (after_peak hg hp h)
  have he : 0 < (1+g)*p-1+2*g := by linarith only [hcut]
  have ho := mul_pos (mul_pos hg hp) he
  rw [← den_sub] at ho
  refine ⟨inv_pos.mpr hd, hp, by nlinarith, ?_, ?_, ?_, by linarith⟩
  · convert inv_mul_cancel₀ hd.ne' using 1
    unfold den
    ring
  · simp
  · exact sub_eq_zero.mp ((price_gap hg hp.le).trans h)

/-- Even without assuming the order of the two contact powers, every
positive solution of the stationary price equations is unique. -/
lemma unique (hg : 0 < g) (hg' : g < 1/2) (c : LowContact g α p s)
    {β q r : ℝ} (hq : 0 < q) (hb : β*g*((1+g)*q+g)*(1+q) = 1)
    (hr : r = 1/β-g^2) (hprice : WL g β q = solo g β r) :
    α = β ∧ p = q ∧ s = r := by
  have hα := slope_eq hg c.private_pos.le c.stationary
  have hβ := slope_eq hg hq.le hb
  have hs := c.single
  have hp := c.price
  rw [hα] at hs
  rw [hβ] at hr
  simp only [one_div, inv_inv] at hs hr
  rw [hs, hα] at hp
  rw [hr, hβ] at hprice
  have hp0 := (price_gap hg c.private_pos.le).symm.trans (sub_eq_zero.mpr hp)
  have hq0 := (price_gap hg hq.le).symm.trans (sub_eq_zero.mpr hprice)
  have he := (gap_antitone hg hg').injOn (after_peak hg c.private_pos hp0).le
    (after_peak hg hq hq0).le (hp0.trans hq0.symm)
  subst q
  exact ⟨hα.trans hβ.symm, rfl, hs.trans hr.symm⟩

open scoped ContDiff

/-- At g = u² and w = u(1+p), the potentially singular ratio is B/w
and the reciprocal slope is D = B w. -/
def B (u w : ℝ) := (1+u^2)*w-u
def D (u w : ℝ) := B u w*w

def eqn (v : ℝ × ℝ) :=
  2*log (B v.1 v.2/v.2) - log (D v.1 v.2) +
    1 - (v.1^4+2*v.1*(v.2-v.1))/D v.1 v.2

lemma rescale {u w : ℝ} (hu : 0 < u) :
    den (u^2) (w/u-1) = D u w ∧ gap (u^2) (w/u-1) = eqn (u,w) := by
  have he : den (u^2) (w/u-1) = D u w := by
    unfold den D B
    field_simp
    ring
  have hq : ((1+u^2)*(w/u-1)+u^2)/(1+(w/u-1)) = B u w/w := by
    rw [show 1+(w/u-1) = w/u by ring, show (1+u^2)*(w/u-1)+u^2 = B u w / u by
      unfold B; field_simp; ring, div_div_div_cancel_right₀ hu.ne']
  refine ⟨he, ?_⟩
  unfold gap eqn
  rw [he, hq, show (u^2)^2 + 2*u^2*(w/u-1) = u^4+2*u*(w-u) by field_simp]

lemma eqn_zero : eqn (0, √(exp 1)) = 0 := by
  have h : 0 < √(exp 1) := by positivity
  simp [eqn, D, B, div_self h.ne', Real.mul_self_sqrt (exp_pos 1).le]

lemma eqn_regular {v : ℝ} (hv : 0 < v) : ContDiffAt ℝ ω eqn (0,v) := by
  unfold eqn D B
  fun_prop (disch := simp; positivity)

lemma hasDerivAt_B {u w : ℝ → ℝ} {a b x : ℝ}
    (hu : HasDerivAt u a x) (hw : HasDerivAt w b x) (hu0 : u x = 0) :
    HasDerivAt (fun y => B (u y) (w y)) (b-a) x := by
  convert (((hu.pow 2).const_add 1).mul hw).sub hu using 1
  · rfl
  · simp [hu0]

lemma hasDerivAt_D {u w : ℝ → ℝ} {a b x : ℝ}
    (hu : HasDerivAt u a x) (hw : HasDerivAt w b x) (hu0 : u x = 0) :
    HasDerivAt (fun y => D (u y) (w y)) ((2*b-a)*w x) x := by
  convert (hasDerivAt_B hu hw hu0).mul hw using 1
  · rfl
  · simp only [B, hu0]
    ring

lemma hasDerivAt_eqn {u w : ℝ → ℝ} {a b x : ℝ}
    (hu : HasDerivAt u a x) (hw : HasDerivAt w b x)
    (hu0 : u x = 0) (hw0 : 0 < w x) :
    HasDerivAt (fun y => eqn (u y, w y)) (-(2*b+3*a)/w x) x := by
  have hB := hasDerivAt_B hu hw hu0
  have hD := hasDerivAt_D hu hw hu0
  have hbn : B (u x) (w x) ≠ 0 := by simpa [B, hu0] using hw0.ne'
  have hdn := mul_ne_zero hbn hw0.ne'
  have hQ := (hB.div hw hw0.ne').log (div_ne_zero hbn hw0.ne')
  have hN := (hu.pow 4).add ((hu.const_mul 2).mul (hw.sub hu))
  convert (((hQ.const_mul 2).sub (hD.log hdn)).add_const 1).sub (hN.div hD hdn) using 1
  · rfl
  · simp [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, D, B, hu0, div_self hw0.ne']
    field_simp
    ring

lemma eqn_nonsingular {v : ℝ} (hv : 0 < v) :
    deriv (fun w => eqn (0,w)) v ≠ 0 := by
  rw [(hasDerivAt_eqn (hasDerivAt_const v (0:ℝ)) (hasDerivAt_id' v) rfl hv).deriv]
  exact div_ne_zero (by norm_num) hv.ne'

/-- A single implicit unknown at the low contact. Its initial derivative
determines all three first-order shifts in the square root of the gain. -/
theorem exists_rescaled :
    ∃ w : ℝ → ℝ, w 0 = √(exp 1) ∧ ContDiffAt ℝ ω w 0 ∧ HasDerivAt w (-3/2) 0 ∧
      ∀ᶠ u in 𝓝 0, eqn (u, w u) = 0 := by
  have hp : 0 < √(exp 1) := by positivity
  obtain ⟨w, hw, hr, _⟩ := Implicit.solve (n := ω) (F := eqn) (s := {(0:ℝ)})
    (a := fun _ => √(exp 1)) (by decide) isCompact_singleton continuousOn_const
    (by rintro x rfl'; rw [mem_singleton_iff.mp rfl']; exact eqn_zero)
    (by rintro x rfl'; rw [mem_singleton_iff.mp rfl']; exact eqn_regular hp)
    (by rintro x rfl'; rw [mem_singleton_iff.mp rfl']; exact eqn_nonsingular hp)
  have he : w 0 = √(exp 1) := hw (mem_singleton 0)
  have hc := (hr 0 (mem_singleton _)).self_of_nhds.1
  have hz : ∀ᶠ u in 𝓝 0, eqn (u,w u) = 0 := (hr 0 (mem_singleton _)).mono fun _ h => h.2
  have hd := (hc.differentiableAt (by decide)).hasDerivAt
  have h0 : HasDerivAt (fun u => eqn (u,w u)) 0 0 :=
    (hasDerivAt_const _ _).congr_of_eventuallyEq hz
  have hp' : 0 < w 0 := he.symm ▸ hp
  have h1 := (hasDerivAt_eqn (hasDerivAt_id' 0) hd rfl hp').unique h0
  have h2 := (div_eq_zero_iff.mp h1).resolve_right hp'.ne'
  exact ⟨w, he, hc, by convert hd using 1; linarith, hz⟩

lemma sqrt_tendsto : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [ContinuousWithinAt, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  · filter_upwards [self_mem_nhdsWithin] with x hx using Real.sqrt_pos.mpr hx

lemma contact_family {w : ℝ → ℝ} (he : w 0 = √(exp 1)) (hc : ContinuousAt w 0)
    (hz : ∀ᶠ u in 𝓝 0, eqn (u,w u) = 0) :
    ∀ᶠ g in 𝓝[>] 0, LowContact g (D (√g) (w (√g)))⁻¹
      (w (√g)/√g-1) (D (√g) (w (√g))-(√g)^4) := by
  have hpos : ∀ᶠ u in 𝓝 0, u < w u :=
    (continuousAt_id.eventually_lt hc (by rw [he]; change 0 < _; positivity))
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := sqrt_tendsto.mono_right nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hs.eventually hpos, hs.eventually hz] with g hg hp h
  have hu : 0 < √g := sqrt_pos.mpr hg
  have hq : 0 < w (√g)/√g-1 := sub_pos.mpr ((one_lt_div hu).mpr hp)
  obtain ⟨hden, hgap⟩ := rescale (w := w (√g)) hu
  rw [sq_sqrt (le_of_lt hg)] at hden hgap
  rw [← hden, show (√g)^4 = g^2 by rw [show 4 = 2*2 from rfl, pow_mul, sq_sqrt (le_of_lt hg)]]
  exact of_gap hg hq (hgap.trans h)

open Asymptotics

/-- An analytic expansion to first order in u becomes a remainder
of order g after u = √g. -/
lemma sqrt_expansion {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffAt ℝ ω f 0) (h0 : f 0 = a) (hd : HasDerivAt f b 0) :
    (fun g : ℝ => f (√g) - (a+b*√g)) =O[𝓝[>] 0] fun g => g := by
  obtain ⟨p,hp⟩ := hf.analyticAt
  have h1 : p.coeff 1 = b := hp.hasDerivAt.unique hd
  have h (u : ℝ) : p.partialSum 2 u = a + b*u := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      hp.coeff_zero, h0, FormalMultilinearSeries.apply_eq_pow_smul_coeff, h1,
      pow_one, smul_eq_mul, mul_comm]
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := sqrt_tendsto.mono_right nhdsWithin_le_nhds
  have ht := (hp.isBigO_sub_partialSum_pow 2).comp_tendsto hs
  simp only [Function.comp_def, zero_add, h] at ht
  apply ht.congr' EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with g hg
  rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), sq_sqrt (le_of_lt hg)]

lemma sqrt_slope {f : ℝ → ℝ} {a b : ℝ} (hd : HasDerivAt f b 0) (h0 : f 0 = a) :
    Tendsto (fun g : ℝ => (f (√g)-a)/√g) (𝓝[>] 0) (𝓝 b) := by
  simpa only [Function.comp_def, smul_eq_mul, zero_add, h0, div_eq_inv_mul] using
    hd.tendsto_slope_zero_right.comp sqrt_tendsto

/-- The contact functions and the size of the first corrections. -/
structure Family (α p s : ℝ → ℝ) : Prop where
  contact : ∀ᶠ g in 𝓝[>] 0, LowContact g (α g) (p g) (s g)
  slope : Tendsto α (𝓝[>] 0) (𝓝 (exp 1)⁻¹)
  private_limit : Tendsto (fun g => √g * p g) (𝓝[>] 0) (𝓝 (√(exp 1)))
  single_limit : Tendsto s (𝓝[>] 0) (𝓝 (exp 1))
  single_shift : Tendsto (fun g => (exp 1-s g)/√g) (𝓝[>] 0) (𝓝 (4*√(exp 1)))
  slope_shift : Tendsto (fun g => (α g-(exp 1)⁻¹)/√g) (𝓝[>] 0)
    (𝓝 (4*√(exp 1)/(exp 1)^2))
  slope_error : (fun g => α g - ((exp 1)⁻¹ + 4*√(exp 1)/(exp 1)^2*√g))
    =O[𝓝[>] 0] fun g => g
  private_error : (fun g => g*p g - √(exp 1)*√g) =O[𝓝[>] 0] fun g => g
  single_error : (fun g => s g/2 - (exp 1/2 - 2*√(exp 1)*√g)) =O[𝓝[>] 0] fun g => g

lemma initial_D {w : ℝ → ℝ} (he : w 0 = √(exp 1)) :
    D 0 (w 0) = exp 1 := by
  simp [D, B, he, mul_self_sqrt (exp_pos 1).le]

lemma initial_derivative {w : ℝ → ℝ} (he : w 0 = √(exp 1))
    (hw : HasDerivAt w (-3/2) 0) :
    HasDerivAt (fun u => D u (w u)) (-4*√(exp 1)) 0 := by
  convert hasDerivAt_D (hasDerivAt_id' 0) hw rfl using 1
  rw [he]
  ring

theorem exists_family : ∃ α p s : ℝ → ℝ, Family α p s := by
  obtain ⟨w, he, hc, hw, hz⟩ := exists_rescaled
  let A (u : ℝ) := (D u (w u))⁻¹
  let M (u : ℝ) := u*(w u-u)
  let S (u : ℝ) := D u (w u)-u^4
  have hd0 := initial_D he
  have hdn : D 0 (w 0) ≠ 0 := hd0.symm ▸ (exp_pos 1).ne'
  have ha0 : A 0 = (exp 1)⁻¹ := congrArg Inv.inv hd0
  have hs0 : S 0 = exp 1 := by simp [S, hd0]
  have hD : ContDiffAt ℝ ω (fun u => D u (w u)) 0 := by unfold D B; fun_prop
  have hA : ContDiffAt ℝ ω A 0 := hD.inv hdn
  have hM : ContDiffAt ℝ ω M 0 := by unfold M; fun_prop
  have hS : ContDiffAt ℝ ω S 0 := hD.sub (by fun_prop)
  have hD' := initial_derivative he hw
  have hA' : HasDerivAt A (4*√(exp 1)/(exp 1)^2) 0 := by
    convert hD'.inv hdn using 1
    rw [hd0]
    ring
  have hM' : HasDerivAt M (√(exp 1)) 0 := by
    convert (hasDerivAt_id' 0).mul (hw.sub (hasDerivAt_id' 0)) using 1
    simp [he]
  have hS' : HasDerivAt S (-4*√(exp 1)) 0 := by
    convert hD'.sub ((hasDerivAt_id' 0).pow 4) using 1
    norm_num
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := sqrt_tendsto.mono_right nhdsWithin_le_nhds
  refine ⟨fun g => A (√g), fun g => w (√g)/√g-1, fun g => S (√g),
    contact_family he hc.continuousAt hz, ?_, ?_, ?_, ?_, sqrt_slope hA' ha0,
    sqrt_expansion hA ha0 hA', ?_, ?_⟩
  · rw [← ha0]
    exact hA.continuousAt.tendsto.comp hs
  · have hlim : Tendsto (fun g : ℝ => w (√g)-√g) (𝓝[>] 0) (𝓝 (√(exp 1))) := by
      simpa only [Function.comp_def, he, sub_zero] using
        (hc.continuousAt.tendsto.comp hs).sub hs
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with g hg
    have hu : 0 < √g := sqrt_pos.mpr hg
    field_simp
  · rw [← hs0]
    exact hS.continuousAt.tendsto.comp hs
  · have hlim := (sqrt_slope hS' hs0).neg
    rw [neg_mul, neg_neg] at hlim
    simpa only [neg_sub, ← neg_div] using hlim
  · have hlim := sqrt_expansion hM (show M 0 = 0 by simp [M]) hM'
    apply hlim.congr' _ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with g hg
    have hu : 0 < √g := sqrt_pos.mpr hg
    unfold M
    rw [zero_add, show g*(w (√g)/√g-1) = √g*(w (√g)-√g) by
      conv_lhs => lhs; rw [← sq_sqrt (le_of_lt hg)]
      field_simp]
  · have hh : HasDerivAt (fun u => S u / 2) (-2*√(exp 1)) 0 := by
      convert hS'.div_const 2 using 1
      ring
    have hlim := sqrt_expansion (f := fun u => S u/2) (hS.div_const 2)
      (congrArg (· / 2) hs0) hh
    simpa only [neg_mul, ← sub_eq_add_neg] using hlim

theorem exists_branch :
    ∃ α p s : ℝ → ℝ, (∀ᶠ g in 𝓝[>] 0, LowContact g (α g) (p g) (s g)) ∧
      Tendsto α (𝓝[>] 0) (𝓝 (exp 1)⁻¹) ∧
      Tendsto (fun g => √g * p g) (𝓝[>] 0) (𝓝 (√(exp 1))) ∧
      Tendsto (fun g => (exp 1 - s g)/√g) (𝓝[>] 0) (𝓝 (4*√(exp 1))) := by
  obtain ⟨a,p,s,h⟩ := exists_family
  exact ⟨a, p, s, h.contact, h.slope, h.private_limit, h.single_shift⟩

/-! Stationary powers at slopes other than the contact slope. -/

/-- The scaled positive solution √g (1+p) of the private equation.
This expression is continuous down to g = 0 for positive α. -/
def scaledRoot (g α : ℝ) :=
  (√g+√(g+4*(1+g)/α))/(2*(1+g))

def power (g α : ℝ) := scaledRoot g α/√g - 1

lemma root_eq (hg : 0 < g) (ha : 0 < α) :
    D (√g) (scaledRoot g α) = 1/α := by
  have hx : 0 < g+4*(1+g)/α := by positivity
  have hf : 0 < 1+g := by positivity
  unfold D B scaledRoot
  rw [sq_sqrt hg.le]
  have hh := Real.sq_sqrt hx.le
  generalize √(g+4*(1+g)/α) = y at hh ⊢
  field_simp at hh ⊢
  linear_combination hh - α * Real.sq_sqrt hg.le

lemma power_den (hg : 0 < g) (ha : 0 < α) :
    den g (power g α) = 1/α := by
  have h := (rescale (w := scaledRoot g α) (sqrt_pos.mpr hg)).1
  rw [sq_sqrt hg.le] at h
  exact h.trans (root_eq hg ha)

lemma stationary_power (hg : 0 < g) (ha : 0 < α) :
    α*g*((1+g)*power g α+g)*(1+power g α) = 1 := by
  rw [show α*g*((1+g)*power g α+g)*(1+power g α) = α*den g (power g α) by
    unfold den; ring, power_den hg ha]
  field_simp

lemma power_pos (hg : 0 < g) (ha : 0 < α) (hlt : α < 1/g^2) :
    0 < power g α := by
  have hu := sqrt_pos.mpr hg
  have hr : 0 < scaledRoot g α := by unfold scaledRoot; positivity
  have he : g^2 < 1/α := by
    rw [lt_div_iff₀ ha, mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hlt
  rw [← root_eq hg ha] at he
  unfold power
  rw [sub_pos, one_lt_div hu]
  by_contra! hle
  have hB : B (√g) (scaledRoot g α) ≤ g*√g := by
    unfold B
    rw [sq_sqrt hg.le]
    linarith only [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1+g)]
  have hh : D (√g) (scaledRoot g α) ≤ g*√g*√g :=
    mul_le_mul hB hle hr.le (by positivity)
  rw [mul_assoc, mul_self_sqrt hg.le, ← sq] at hh
  exact he.not_ge hh

lemma den_strictMono (hg : 0 < g) : StrictMonoOn (den g) (Ici 0) := by
  intro p hp q hq h
  have hp0 : 0 ≤ p := hp
  have hq0 : 0 ≤ q := hq
  unfold den
  gcongr

lemma eq_power_of_stationary (hg : 0 < g) (ha : 0 < α) (hlt : α < 1/g^2)
    (hp : 0 ≤ p) (h : α*g*((1+g)*p+g)*(1+p) = 1) :
    p = power g α := by
  apply (den_strictMono hg).injOn hp (power_pos hg ha hlt).le
  rw [power_den hg ha, one_div, slope_eq hg hp h, inv_inv]

lemma power_strictAnti (hg : 0 < g) :
    StrictAntiOn (power g) (Ioo 0 (1/g^2)) := by
  intro a ha b hb hab
  have hpa := power_pos hg ha.1 ha.2
  have hpb := power_pos hg hb.1 hb.2
  apply ((den_strictMono hg).lt_iff_lt hpb.le hpa.le).mp
  rw [power_den hg hb.1, power_den hg ha.1]
  exact one_div_lt_one_div_of_lt ha.1 hab

lemma compact_power (hg : 0 < g) (hg' : g < 1/100) (ha : α ∈ Icc (1/4:ℝ) 10) :
    α ∈ Ioo 0 (1/g^2) ∧ 1 < power g α := by
  have ha0 : 0 < α := by linarith only [ha.1]
  have hlt : α < 1/g^2 := by
    apply lt_of_le_of_lt ha.2
    rw [lt_div_iff₀ (by positivity : 0 < g^2)]
    nlinarith
  refine ⟨⟨ha0, hlt⟩, ?_⟩
  apply ((den_strictMono hg).lt_iff_lt (mem_Ici.mpr zero_le_one) (power_pos hg ha0 hlt).le).mp
  rw [power_den hg ha0]
  have hi := one_div_le_one_div_of_le ha0 ha.2
  apply lt_of_lt_of_le _ hi
  unfold den
  nlinarith

theorem price_strictMono (hg : 0 < g) (hg' : g < 1/100) :
    StrictMonoOn (fun a => WL g a (power g a) - solo g a (1/a-g^2)) (Icc (1/4:ℝ) 10) := by
  have hprice (a : ℝ) (ha : a ∈ Icc (1/4:ℝ) 10) :
      WL g a (power g a) - solo g a (1/a-g^2) = gap g (power g a) := by
    obtain ⟨ha0, hp⟩ := compact_power hg hg' ha
    have h := price_gap hg (zero_le_one.trans hp.le)
    rw [power_den hg ha0.1, one_div, inv_inv] at h
    simpa only [one_div] using h
  intro a ha b hb hab
  obtain ⟨ha0, hpa⟩ := compact_power hg hg' ha
  obtain ⟨hb0, hpb⟩ := compact_power hg hg' hb
  have hc : (1-2*g)/(1+g) < 1 := by rw [div_lt_one (by positivity : 0 < 1+g)]; linarith
  dsimp only
  rw [hprice a ha, hprice b hb]
  exact gap_antitone hg (by linarith) (hc.trans hpb).le (hc.trans hpa).le
    (power_strictAnti hg ha0 hb0 hab)

lemma WL_upper (hg : 0 < g) (hp : 0 ≤ p) {q : ℝ} (hq : 0 ≤ q)
    (h : α*g*((1+g)*p+g)*(1+p) = 1) : WL g α q ≤ WL g α p := by
  have hc : 0 < 1+p := by positivity
  have hk : 0 < (1+g)*p+g := by positivity
  have hu : 0 < 1+q := by positivity
  have hv : 0 < (1+g)*q+g := by positivity
  have hi := log_le_sub_one_of_pos (div_pos (div_pos hv hu) (div_pos hk hc))
  rw [log_div (div_pos hv hu).ne' (div_pos hk hc).ne'] at hi
  have he : (((1+g)*q+g)/(1+q)) / (((1+g)*p+g)/(1+p)) - 1 =
      α*g*(q-p)-(q-p)^2/(((1+g)*p+g)*(1+p)*(1+q)) := by
    field_simp
    linear_combination -(q-p)*(1+q)*h
  rw [he] at hi
  have hs : 0 ≤ (q-p)^2/(((1+g)*p+g)*(1+p)*(1+q)) := by positivity
  unfold WL
  linarith only [hi, hs]

lemma solo_upper (hg : 0 < g) (ha : 0 < α) (hs : s = 1/α-g^2)
    {t : ℝ} (ht : 0 ≤ t) : solo g α t ≤ solo g α s := by
  have h1 : s+g^2=1/α := by rw [hs, sub_add_cancel]
  have h2 : 0 < s+g^2 := h1.symm ▸ (by positivity : 0 < 1/α)
  have h3 : 0 < t+g^2 := by positivity
  have hi := log_le_sub_one_of_pos (div_pos h3 h2)
  rw [log_div h3.ne' h2.ne', h1, div_div_eq_mul_div, div_one] at hi
  unfold solo
  rw [hs, sub_add_cancel]
  have hh : α*(1/α-g^2) = 1-α*g^2 := by field_simp
  rw [hh]
  linarith only [hi]

/-- Comparison with the stationary powers, at every interior slope. -/
theorem stationary_maxima (hg : 0 < g) (ha : 0 < α) (hlt : α < 1/g^2) :
    0 < power g α ∧ 0 < 1/α-g^2 ∧
    (∀ p : ℝ, 0 ≤ p → WL g α p ≤ WL g α (power g α)) ∧
    (∀ s : ℝ, 0 ≤ s → solo g α s ≤ solo g α (1/α-g^2)) := by
  have hp := power_pos hg ha hlt
  refine ⟨hp, ?_, fun _ h => WL_upper hg hp.le h (stationary_power hg ha),
    fun _ h => solo_upper hg ha rfl h⟩
  rw [sub_pos, lt_div_iff₀ ha, mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp hlt

section Limits
variable {ι : Type*} {l : Filter ι} {G a : ι → ℝ} {a₀ : ℝ}

lemma root_zero (a₀ : ℝ) : scaledRoot 0 a₀ = 1 / √a₀ := by
  have h4 : √(4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  simp only [scaledRoot, sqrt_zero, add_zero, zero_add, mul_one,
    sqrt_div (by norm_num : (0:ℝ) ≤ 4), h4]
  ring

lemma root_limit (hg : Tendsto G l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 a₀)) (ha0 : 0 < a₀) :
    Tendsto (fun i => scaledRoot (G i) (a i)) l (𝓝 (1/√a₀)) := by
  have h := hg.mono_right nhdsWithin_le_nhds
  have hc := h.const_add 1
  have hi := (h.sqrt.add (h.add ((hc.const_mul 4).div ha ha0.ne')).sqrt).div
    (hc.const_mul 2) (by norm_num)
  rw [← root_zero]
  exact hi

lemma private_limit (hg : Tendsto G l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 a₀)) (ha0 : 0 < a₀) :
    Tendsto (fun i => √(G i)*power (G i) (a i)) l (𝓝 (1/√a₀)) := by
  have hu : Tendsto (fun i => √(G i)) l (𝓝 0) :=
    (sqrt_tendsto.comp hg).mono_right nhdsWithin_le_nhds
  have ht := (root_limit hg ha ha0).sub hu
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hg.eventually self_mem_nhdsWithin] with i hi
  have h0 : 0 < √(G i) := sqrt_pos.mpr hi
  unfold power
  field_simp

lemma log_bounds {u v : ℝ} (hu : 0 < u) (hv : 0 < 1+u*v) :
    v/(1+u*v) ≤ log (1+u*v)/u ∧ log (1+u*v)/u ≤ v := by
  constructor
  · have hi := log_le_sub_one_of_pos (inv_pos.mpr hv)
    rw [log_inv] at hi
    rw [le_div_iff₀ hu, show v/(1+u*v)*u = 1-(1+u*v)⁻¹ by
      rw [div_mul_eq_mul_div, div_eq_iff hv.ne', sub_mul, inv_mul_cancel₀ hv.ne']
      ring]
    linarith
  · rw [div_le_iff₀ hu]
    linarith only [log_le_sub_one_of_pos hv]

lemma log_scaled_limit {u b : ι → ℝ} {c : ℝ}
    (hu : Tendsto u l (𝓝[>] 0)) (hb : Tendsto b l (𝓝 c)) :
    Tendsto (fun i => log (1+u i*b i)/u i) l (𝓝 c) := by
  have hq : Tendsto (fun i => 1+u i*b i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := l)).add
      ((hu.mono_right nhdsWithin_le_nhds).mul hb)
  have he := hb.div hq one_ne_zero
  rw [div_one] at he
  have ht : ∀ᶠ i in l, b i/(1+u i*b i) ≤ log (1+u i*b i)/u i ∧
      log (1+u i*b i)/u i ≤ b i := by
    filter_upwards [hu.eventually self_mem_nhdsWithin, hq.eventually (lt_mem_nhds zero_lt_one)]
      with i hi hj using log_bounds hi hj
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' he hb
    (ht.mono fun _ h => h.1) (ht.mono fun _ h => h.2)

lemma WL_rescale (hg : 0 < g) (ha : 0 < α) :
    WL g α (power g α) / √g =
      2 * (log (1+√g*(√g-(scaledRoot g α)⁻¹))/√g - α*(√g*power g α)) := by
  have hw : 0 < scaledRoot g α := by unfold scaledRoot; positivity
  have hu := sqrt_pos.mpr hg
  have hq : ((1+g)*power g α+g)/(1+power g α) = 1+√g*(√g-(scaledRoot g α)⁻¹) := by
    unfold power
    rw [add_sub_cancel, div_div_eq_mul_div]
    field_simp
    linear_combination -(scaledRoot g α)*Real.sq_sqrt hg.le
  unfold WL
  rw [hq]
  field_simp
  linear_combination α*power g α*Real.sq_sqrt hg.le

/-- This limit allows the slope and the gain to vary jointly. -/
theorem WL_limit (hg : Tendsto G l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 a₀)) (ha0 : 0 < a₀) :
    Tendsto (fun i => WL (G i) (a i) (power (G i) (a i))/√(G i)) l
      (𝓝 (-4*√a₀)) := by
  have hu : Tendsto (fun i => √(G i)) l (𝓝[>] 0) := sqrt_tendsto.comp hg
  have hb : Tendsto (fun i => √(G i) - (scaledRoot (G i) (a i))⁻¹) l (𝓝 (-√a₀)) := by
    simpa only [zero_sub, one_div, inv_inv] using
      (hu.mono_right nhdsWithin_le_nhds).sub ((root_limit hg ha ha0).inv₀ (by positivity))
  have hi := ((log_scaled_limit hu hb).sub (ha.mul (private_limit hg ha ha0))).const_mul 2
  have he : 2*(-√a₀-a₀*(1/√a₀)) = -4*√a₀ := by
    field_simp
    linear_combination 2 * sq_sqrt ha0.le
  rw [he] at hi
  apply hi.congr'
  filter_upwards [hg.eventually self_mem_nhdsWithin, ha.eventually (lt_mem_nhds ha0)]
    with i hi hj using (WL_rescale hi hj).symm

end Limits
lemma slope_lt (c : LowContact g α p s) (hg : 0 < g) : α < 1/g^2 := by
  have hh : g^2 < 1/α := by linarith only [c.single, c.single_pos]
  rwa [lt_div_iff₀ (by positivity : 0 < g^2), mul_comm, ← lt_div_iff₀ c.slope_pos]

lemma power_eq (c : LowContact g α p s) (hg : 0 < g) : power g α = p :=
  (eq_power_of_stationary hg c.slope_pos (c.slope_lt hg) c.private_pos.le c.stationary).symm

/-- Global uniqueness at every sufficiently small positive gain, with no
prior compact restriction on the slope. -/
theorem existsUnique_slope :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∃! a : ℝ, a ∈ Ioo 0 (1/g^2) ∧
      WL g a (power g a) = solo g a (1/a-g^2) := by
  obtain ⟨a,p,s,h⟩ := exists_family
  have ht : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1/2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [h.contact, self_mem_nhdsWithin, ht] with g hc hg hg'
  refine ⟨a g, ⟨⟨hc.slope_pos,hc.slope_lt hg⟩, ?_⟩, ?_⟩
  · rw [hc.power_eq hg, ← hc.single, hc.price]
  · rintro b ⟨hb, hprice⟩
    exact (hc.unique hg hg' (power_pos hg hb.1 hb.2)
      (stationary_power hg hb.1) rfl hprice).1.symm

/-- An arithmetic-geometric mean bound with no Taylor remainder. -/
lemma price_upper (hg : 0 < g) (ha : 0 < α) (hp : 0 ≤ p) :
    WL g α p ≤ -4*√(α*g) + 2*(1+α)*g := by
  have hc : 0 < 1+p := by positivity
  have he : ((1+g)*p+g)/(1+p) = 1+g-1/(1+p) := by field_simp; ring
  have hl := log_le_sub_one_of_pos (show 0 < ((1+g)*p+g)/(1+p) by positivity)
  have hm : 2*√(α*g) ≤ 1/(1+p) + α*g*(1+p) := by
    have hh := sq_nonneg (√(α*g)*(1+p)-1)
    rw [sub_sq, mul_pow, sq_sqrt (mul_pos ha hg).le] at hh
    field_simp
    linarith only [hh]
  rw [he] at hl
  unfold WL
  rw [he]
  linarith only [hl, hm]

/-- The trial private power 1/√(αg) gives the opposite inequality. -/
lemma price_lower (hg : 0 < g) (ha : 0 < α) (hp : 0 ≤ p)
    (h : α*g*((1+g)*p+g)*(1+p)=1) : -4*√(α*g) ≤ WL g α p := by
  let u := √(α*g)
  have hu : 0 < u := by unfold u; positivity
  apply le_trans _ (WL_upper hg hp (q := 1/u) (by positivity) h)
  have he : ((1+g)*(1/u)+g)/(1+1/u) = 1/(1+u)+g := by
    field_simp
    ring
  have hf : α*g*(1/u) = u := by
    rw [← show u^2 = α*g from sq_sqrt (mul_pos ha hg).le]
    field_simp
  have hi := log_le_log (by positivity : 0 < 1/(1+u))
    (le_add_of_nonneg_right hg.le)
  rw [one_div, log_inv] at hi
  have hj := log_le_sub_one_of_pos (by positivity : 0 < 1+u)
  unfold WL
  rw [he, hf, one_div]
  change -4*u ≤ _
  linarith only [hi,hj]

theorem uniform_price (hg : 0 < g) (hg' : g < 1/100) (ha : α ∈ Icc (1/4:ℝ) 10) :
    |WL g α (power g α) + 4*√α*√g| ≤ 22*g := by
  obtain ⟨ha',hp⟩ := compact_power hg hg' ha
  have hp0 : 0 ≤ power g α := zero_le_one.trans hp.le
  have hl := price_lower hg ha'.1 hp0 (stationary_power hg ha'.1)
  have hu := price_upper hg ha'.1 hp0
  rw [sqrt_mul ha'.1.le] at hl hu
  rw [abs_le]
  constructor <;> nlinarith only [hl,hu,mul_le_mul_of_nonneg_right ha.2 hg.le,hg]

/-- Increasing the slope beyond the lower contact costs at most
2gp times the slope change, with p frozen at the contact. -/
theorem frozen_lower (hg : 0 < g) (c : LowContact g α p s) {β q : ℝ}
    (hq : 0 ≤ q) (hb : β*g*((1+g)*q+g)*(1+q) = 1) :
    WL g α p - 2*g*p*(β-α) ≤ WL g β q := by
  have hh := WL_upper hg hq c.private_pos.le hb
  unfold WL at *
  linarith only [hh]

theorem frozen_quarter (hg : 0 < g) (c : LowContact g α p s) (hsmall : 2*g*p ≤ 1/4)
    {β q : ℝ} (hα : α ≤ β) (hq : 0 ≤ q) (hb : β*g*((1+g)*q+g)*(1+q) = 1) :
    WL g α p - (β-α)/4 ≤ WL g β q := by
  linarith only [frozen_lower hg c hq hb, mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr hα)]

theorem Family.eventually_small {a q t : ℝ → ℝ} (h : Family a q t) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, 2*g*q g ≤ 1/4 := by
  have hu : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := sqrt_tendsto.mono_right nhdsWithin_le_nhds
  have ht := (hu.mul h.private_limit).const_mul 2
  rw [zero_mul, mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    self_mem_nhdsWithin] with g hg hp
  change 2*(√g*(√g*q g)) < 1/4 at hg
  rw [← mul_assoc (√g) (√g), mul_self_sqrt (le_of_lt hp), ← mul_assoc] at hg
  exact hg.le

/-- A direct lower bound for the single-user price gap used when
combining the two ends of the time-division interval. -/
theorem division_gap (hg : 0 < g) (c : LowContact g α p s) {β q t : ℝ}
    (hβ : 0 < β) (ht : t = 1/β-g^2) (hq : 0 ≤ q) :
    (s - 2*g*q)*α*β*(t-s) ≤ solo g β t - WL g β q := by
  have hi := WL_upper hg c.private_pos.le hq c.stationary
  have hj := solo_upper hg hβ ht c.single_pos.le
  have he := c.price
  have ha := c.slope_pos
  have hr : α*β*(t-s) = α-β := by
    rw [ht, c.single]
    field_simp
    ring
  rw [show (s-2*g*q)*α*β*(t-s) = (s-2*g*q)*(α*β*(t-s)) by ring, hr]
  unfold WL solo at *
  linarith only [hi,hj,he]

theorem noisy_complement (hg : 0 < g) (hs : g ≤ 1/100) (c : LowContact g α p s)
    {q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (h : 1 < 4*g*(1+q)^2) :
    α ≤ (den g q)⁻¹ ∧ (den g q)⁻¹ ≤ 10 := by
  have hd := den_pos hg hq
  constructor
  · rw [slope_eq hg c.private_pos.le c.stationary]
    exact (inv_le_inv₀ (den_pos hg c.private_pos.le) hd).mpr
      ((den_strictMono hg).monotoneOn hq c.private_pos.le hqp)
  · have hq1 : 1 < q := by
      by_contra! he
      have hh : (1+q)^2 ≤ 4 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left hh hg.le, hs, h]
    have hi : (1+q)/2 ≤ (1+g)*q+g := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ g*(1+q))
    rw [← one_div, div_le_iff₀ hd]
    unfold den
    linarith only [hm,h]

theorem Family.division_gap_eventually {a p s : ℝ → ℝ} (h : Family a p s)
    {ι : Type*} {l : Filter ι} {G T : ι → ℝ} (hg : Tendsto G l (𝓝[>] 0))
    (ht : Tendsto T l (𝓝 (exp 1))) (hs : ∀ᶠ i in l, s (G i) ≤ T i) :
    ∀ᶠ i in l, (T i - s (G i))/(2*exp 1) ≤ solo (G i) (1/(T i + G i^2)) (T i) -
      WL (G i) (1/(T i + G i^2)) (power (G i) (1/(T i + G i^2))) := by
  let β (i : ι) := 1/(T i+G i^2)
  have he := exp_pos 1
  have hb : Tendsto β l (𝓝 (exp 1)⁻¹) := by
    have ht' := ht.add ((hg.mono_right nhdsWithin_le_nhds).pow 2)
    rw [zero_pow (by decide : 2 ≠ 0), add_zero] at ht'
    simpa only [β, one_div] using ht'.inv₀ he.ne'
  have hu : Tendsto (fun i => √(G i)) l (𝓝 0) :=
    (sqrt_tendsto.comp hg).mono_right nhdsWithin_le_nhds
  have hq := LowContact.private_limit hg hb (inv_pos.mpr he)
  have hsmall : Tendsto (fun i => 2*G i*power (G i) (β i)) l (𝓝 0) := by
    have hh := (hu.mul hq).const_mul 2
    rw [zero_mul, mul_zero] at hh
    apply hh.congr'
    filter_upwards [hg.eventually self_mem_nhdsWithin] with i hi
    rw [← mul_assoc (√(G i)) (√(G i)), mul_self_sqrt (le_of_lt hi), ← mul_assoc]
  have hcoeff := (((h.single_limit.comp hg).sub hsmall).mul (h.slope.comp hg)).mul hb
  rw [sub_zero, mul_inv_cancel₀ he.ne', one_mul] at hcoeff
  have hcut : 1/(2*exp 1) < (exp 1)⁻¹ := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt he (by linarith)
  filter_upwards [hcoeff.eventually (lt_mem_nhds hcut), hg.eventually h.contact, hs,
    hg.eventually self_mem_nhdsWithin, hb.eventually (lt_mem_nhds (inv_pos.mpr he)),
    hq.eventually (lt_mem_nhds (by positivity : 0 < 1 / √((exp 1)⁻¹)))]
    with i hi hc hst hgi hbi hpi
  have hp : 0 ≤ power (G i) (β i) := by
    by_contra! he'
    exact (mul_neg_of_pos_of_neg (sqrt_pos.mpr hgi) he').not_ge hpi.le
  have ht' : T i = 1/β i - G i^2 := by simp [β]
  apply le_trans _ (division_gap hgi hc hbi ht' hp)
  rw [show (T i - s (G i))/(2*exp 1) = 1/(2*exp 1)*(T i - s (G i)) by ring]
  exact mul_le_mul_of_nonneg_right hi.le (sub_nonneg.mpr hst)

end LowContact
end Six
