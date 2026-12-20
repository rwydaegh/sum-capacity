import Six.Contacts
import Six.Implicit

/-! Continuation of the stationary powers of phase A.
Solve for the total power first, holding the private power fixed. In the
second equation substitute the first equation for the term with denominator
Z. At zero gain the resulting residual is affine in the private power. -/

noncomputable section
namespace Six
open Real Filter Topology
open scoped ContDiff

namespace Shared

private def r₀ (h : ℝ) : ℝ := h / (1 - (exp 1)⁻¹) - 1
private def base (h : ℝ) : Params × ℝ := (priceBase h, r₀ h)
private def coeff (u : Params) (z : ℝ) : ℝ :=
  u.2.1 - u.1*u.2.2*(1+u.1)/K u.1 z

private def total (p : (Params × ℝ) × ℝ) : ℝ :=
  coeff p.1.1 p.2 * Z p.1.1.1 p.2 p.1.2 - (1-2*p.1.1.1*p.1.1.2.2)

private def priv (z : Params × ℝ → ℝ) (p : Params × ℝ) : ℝ :=
  (1/(1+p.1.1*p.2)-coeff p.1 (z p)) * (1+(1+p.1.1)*p.2) - p.1.2.2*(1+p.1.1)

private theorem gap : 0 < 1 - (exp 1)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one))

private theorem total_zero (p : Plane) (r z : ℝ) :
    total (((0,p),r),z) = p.1 * z - 1 := by
  simp [total, coeff, Z]

private theorem priv_zero (z : Params × ℝ → ℝ) (p : Plane) (r : ℝ) :
    priv z ((0,p),r) = (1-p.1) * (1+r) - p.2 := by
  simp [priv, coeff]

private theorem solveTotal :
    ∃ z : Params × ℝ → ℝ, ∀ h ∈ spanH,
      z (base h) = exp 1 ∧
      ∀ᶠ p in 𝓝 (base h), ContDiffAt ℝ ω z p ∧ total (p, z p) = 0 := by
  have hc : IsCompact (base '' spanH) := isCompact_Icc.image (by unfold base priceBase r₀; fun_prop)
  have he : ∀ p ∈ base '' spanH, total (p, exp 1) = 0 := by
    rintro _ ⟨h, _, rfl⟩
    unfold base priceBase
    rw [total_zero]
    simp [exp_ne_zero]
  have hf : ∀ p ∈ base '' spanH, ContDiffAt ℝ ω total (p, exp 1) := by
    rintro _ ⟨h, _, rfl⟩
    unfold total coeff Z K
    fun_prop (disch := simp [base, priceBase, exp_ne_zero])
  have hd : ∀ p ∈ base '' spanH, deriv (fun y => total (p,y)) (exp 1) ≠ 0 := by
    rintro _ ⟨h, _, rfl⟩
    unfold base priceBase
    simp only [total_zero]
    rw [(((hasDerivAt_id' (exp 1)).const_mul (exp 1)⁻¹).sub_const 1).deriv]
    simp [exp_ne_zero]
  obtain ⟨z, hz, hz', _⟩ := Implicit.solve (n := ω) (a := fun _ => exp 1) (F := total)
    (by decide) hc continuousOn_const he hf hd
  exact ⟨z, fun h hh => ⟨hz ⟨h, hh, rfl⟩, hz' _ ⟨h, hh, rfl⟩⟩⟩

private theorem solvePriv (z : Params × ℝ → ℝ)
    (hz : ∀ h ∈ spanH, z (base h) = exp 1 ∧ ContDiffAt ℝ ω z (base h)) :
    ∃ r : Params → ℝ, ∀ h ∈ spanH,
      r (priceBase h) = r₀ h ∧
      ∀ᶠ u in 𝓝 (priceBase h), ContDiffAt ℝ ω r u ∧ priv z (u, r u) = 0 := by
  have hc : IsCompact (priceBase '' spanH) := isCompact_Icc.image (by unfold priceBase; fun_prop)
  let a : Params → ℝ := fun u => r₀ u.2.2
  have ha : Continuous a := by unfold a r₀; fun_prop
  have he : ∀ u ∈ priceBase '' spanH, priv z (u, a u) = 0 := by
    rintro _ ⟨h, _, rfl⟩
    change priv z ((0,(exp 1)⁻¹,h),r₀ h) = 0
    rw [priv_zero]
    simp only [r₀, add_sub_cancel, mul_div_cancel₀ _ gap.ne', sub_self]
  have hf : ∀ u ∈ priceBase '' spanH, ContDiffAt ℝ ω (priv z) (u, a u) := by
    rintro _ ⟨h, hh, rfl⟩
    change ContDiffAt ℝ ω (priv z) (base h)
    obtain ⟨heq, hdiff⟩ := hz h hh
    unfold priv coeff K
    fun_prop (disch := simp [show (base h).1.1 = 0 from rfl, heq, exp_ne_zero])
  have hd : ∀ u ∈ priceBase '' spanH, deriv (fun y => priv z (u,y)) (a u) ≠ 0 := by
    rintro _ ⟨h, _, rfl⟩
    change deriv (fun y => priv z ((0,(exp 1)⁻¹,h), y)) (r₀ h) ≠ 0
    simp only [priv_zero]
    rw [((((hasDerivAt_id' (r₀ h)).const_add 1).const_mul (1-(exp 1)⁻¹)).sub_const h).deriv]
    simpa only [mul_one] using gap.ne'
  obtain ⟨r, hr, hr', _⟩ := Implicit.solve (n := ω) (a := a) (F := priv z) (by decide) hc ha.continuousOn he hf hd
  exact ⟨r, fun h hh => ⟨hr ⟨h, hh, rfl⟩, hr' _ ⟨h, hh, rfl⟩⟩⟩

private theorem stationarity (u : Params) (z : Params × ℝ → ℝ) (r : ℝ)
    (ht : total ((u,r),z (u,r)) = 0) (hp : priv z (u,r) = 0)
    (hZ : Z u.1 (z (u,r)) r ≠ 0) (hR : 1 + (1+u.1)*r ≠ 0) :
    u.2.1 = (1-2*u.1*u.2.2)/Z u.1 (z (u,r)) r + u.1*u.2.2*(1+u.1)/K u.1 (z (u,r)) ∧
    0 = (1-2*u.1*u.2.2)/Z u.1 (z (u,r)) r - 1/(1+u.1*r) + u.2.2*(1+u.1)/(1+(1+u.1)*r) := by
  have ht' : coeff u (z (u,r)) = (1-2*u.1*u.2.2)/Z u.1 (z (u,r)) r :=
    (eq_div_iff hZ).mpr (sub_eq_zero.mp ht)
  have hp' : 1/(1+u.1*r) - coeff u (z (u,r)) = u.2.2*(1+u.1)/(1+(1+u.1)*r) :=
    (eq_div_iff hR).mpr (sub_eq_zero.mp hp)
  rw [← ht', ← hp']
  exact ⟨(sub_add_cancel _ _).symm, by ring⟩

end Shared

open Shared

/-- Both stationary powers of phase A have a common analytic continuation
in gain and prices on a neighborhood of the zero-gain graph. -/
theorem exists_shared_analytic :
    ∃ z r, Shared z r ∧ ∀ h ∈ spanH, ∀ᶠ u in 𝓝 (priceBase h),
      ContDiffAt ℝ ω z u ∧ ContDiffAt ℝ ω r u := by
  obtain ⟨z, hz⟩ := solveTotal
  obtain ⟨r, hr⟩ := solvePriv z (fun h hh =>
    ⟨(hz h hh).1, (hz h hh).2.self_of_nhds.1⟩)
  let f : Params → ℝ := fun u => z (u,r u)
  have core (h : ℝ) (hh : h ∈ spanH) :
      ∀ᶠ u in 𝓝 (priceBase h), ContDiffAt ℝ ω f u ∧ ContDiffAt ℝ ω r u ∧
        total ((u,r u),f u) = 0 ∧ priv z (u,r u) = 0 := by
    have hc : Tendsto (fun u => (u,r u)) (𝓝 (priceBase h)) (𝓝 (base h)) := by
      unfold base
      rw [← (hr h hh).1]
      exact continuousAt_id.prodMk (hr h hh).2.self_of_nhds.1.continuousAt
    filter_upwards [hc.eventually (hz h hh).2, (hr h hh).2] with u hu hv
    exact ⟨hu.1.comp u (contDiffAt_id.prodMk hv.1), hv.1, hu.2, hv.2⟩
  refine ⟨f, r, ⟨?_, ?_⟩, fun h hh => (core h hh).mono (fun _ hu => ⟨hu.1, hu.2.1⟩)⟩
  · intro h hh
    have h₀ := (core h hh).self_of_nhds
    have hf₀ : f (priceBase h) = exp 1 := by
      unfold f
      rw [(hr h hh).1]
      exact (hz h hh).1
    have hzc : ContinuousAt (fun u : Params => Z u.1 (f u) (r u)) (priceBase h) :=
      h₀.1.continuousAt.add (continuousAt_fst.mul (continuousAt_const.add h₀.2.1.continuousAt))
    have hrc : ContinuousAt (fun u : Params => 1+(1+u.1)*r u) (priceBase h) :=
      continuousAt_const.add ((continuousAt_const.add continuousAt_fst).mul h₀.2.1.continuousAt)
    have hZ : Z (priceBase h).1 (f (priceBase h)) (r (priceBase h)) ≠ 0 := by
      rw [hf₀]
      simp [Z, priceBase, exp_ne_zero]
    have hR : 1 + (1+(priceBase h).1)*r (priceBase h) ≠ 0 := by
      rw [(hr h hh).1]
      simp only [priceBase, r₀, add_zero, one_mul, add_sub_cancel]
      exact div_ne_zero (lt_of_lt_of_le zero_lt_one hh.1).ne' gap.ne'
    filter_upwards [core h hh, hzc.eventually_ne hZ,
      hrc.eventually_ne hR] with u hu hzu hru
    exact ⟨hu.1.of_le (by simp), hu.2.1.of_le (by simp),
      stationarity u z (r u) hu.2.2.1 hu.2.2.2 hzu hru⟩
  · intro h hh
    have hc : Tendsto (fun p : Plane => ((0,p) : Params)) (𝓝 ((exp 1)⁻¹,h)) (𝓝 (priceBase h)) :=
      continuousAt_const.prodMk continuousAt_id
    have hα : ∀ᶠ p : Plane in 𝓝 ((exp 1)⁻¹,h), p.1 ≠ 0 :=
      continuousAt_fst.eventually_ne (inv_ne_zero (exp_ne_zero 1))
    have hgap : ∀ᶠ p : Plane in 𝓝 ((exp 1)⁻¹,h), 1-p.1 ≠ 0 :=
      (continuousAt_const.sub continuousAt_fst).eventually_ne gap.ne'
    filter_upwards [hc.eventually (core h hh), hα, hgap] with p hp ha hg
    have ht := hp.2.2.1
    have hr' := hp.2.2.2
    rw [total_zero] at ht
    rw [priv_zero] at hr'
    exact ⟨(eq_div_iff ha).mpr (by rw [mul_comm]; exact sub_eq_zero.mp ht),
      eq_sub_of_add_eq ((eq_div_iff hg).mpr (by rw [mul_comm, add_comm]; exact sub_eq_zero.mp hr'))⟩

theorem exists_shared : ∃ z r, Shared z r := by
  obtain ⟨z, r, h, _⟩ := exists_shared_analytic
  exact ⟨z, r, h⟩

end Six
