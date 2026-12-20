import Six.Contacts
import Six.Implicit

/-! The two stationary powers for phase S. At zero gain, the first
equation fixes the private power independently of the common power. -/

noncomputable section
namespace Six
open Real Filter Topology Set
open scoped ContDiff

namespace Single

private abbrev Free := Params × ℝ

private def point (h : ℝ) : Free := (priceBase h, exp 1 * (h - 1))

private theorem sum_ne {h : ℝ} (hh : h ∈ spanH) :
    exp 1 + exp 1 * (h - 1) ≠ 0 := by
  have hh' : 0 < h := lt_of_lt_of_le zero_lt_one hh.1
  rw [show exp 1 + exp 1 * (h - 1) = exp 1 * h by ring]
  positivity

private def F (p : Free × ℝ) :=
  let g := p.1.1.1
  let α := p.1.1.2.1
  let h := p.1.1.2.2
  let t := p.1.2
  let s := p.2
  (α - g*h*(1/(s+g+t)+1/(s+g^2)-1/(s+g))) * Zs g s t - (1-g*h)

private theorem smooth_F {h : ℝ} (hh : h ∈ spanH) :
    ContDiffAt ℝ ω F (point h, exp 1) := by
  unfold F Zs
  fun_prop (disch := simp [point, priceBase, sum_ne hh, exp_ne_zero])

private theorem deriv_F (h : ℝ) :
    deriv (fun s => F (point h, s)) (exp 1) ≠ 0 := by
  simp [F, point, priceBase, Zs]

private theorem eq_of_residual {a b c d : ℝ} (hc : c ≠ 0)
    (he : (a - b) * c - d = 0) : a = d / c + b := by
  rw [← sub_eq_iff_eq_add, eq_div_iff hc]
  exact sub_eq_zero.mp he

private def First (S : Free → ℝ) : Prop :=
  ∀ h ∈ spanH, ∀ᶠ p in 𝓝 (point h), ContDiffAt ℝ ω S p ∧
    p.1.2.1 = (1-p.1.1*p.1.2.2)/Zs p.1.1 (S p) p.2 +
      p.1.1*p.1.2.2*(1/(S p+p.1.1+p.2)+1/(S p+p.1.1^2)-1/(S p+p.1.1))

private theorem first :
    ∃ S : Free → ℝ, (∀ h ∈ spanH, S (point h) = exp 1) ∧ First S := by
  have hc : IsCompact (point '' spanH) :=
    isCompact_Icc.image (by unfold point priceBase; fun_prop)
  obtain ⟨S, hS, hreg, _⟩ := Implicit.solve (n := ω) (F := F)
    (a := fun _ => exp 1) (by decide) hc
    continuousOn_const (by rintro _ ⟨h, _, rfl⟩; simp [F, point, priceBase, Zs, exp_ne_zero])
    (by rintro _ ⟨h, hh, rfl⟩; exact smooth_F hh)
    (by rintro _ ⟨h, _, rfl⟩; exact deriv_F h)
  have he (h : ℝ) (hh : h ∈ spanH) : S (point h) = exp 1 := hS ⟨h, hh, rfl⟩
  refine ⟨S, he, ?_⟩
  intro h hh
  have hs := hreg (point h) ⟨h, hh, rfl⟩
  have hs' := hs.self_of_nhds.1.continuousAt
  have hz : ContinuousAt (fun p : Free => Zs p.1.1 (S p) p.2) (point h) := by
    unfold Zs
    fun_prop
  have hn := hz.eventually_ne
    (show Zs (point h).1.1 (S (point h)) (point h).2 ≠ 0 by
      rw [he h hh]; simp [Zs, point, priceBase, exp_ne_zero])
  filter_upwards [hs, hn] with p hp hne
  exact ⟨hp.1, eq_of_residual hne hp.2⟩

private def G (S : Free → ℝ) (p : Free) :=
  let g := p.1.1
  let α := p.1.2.1
  let h := p.1.2.2
  (α - g*(1-g*h)/Zs g (S p) p.2) * (S p+g+p.2) - h

private theorem smooth_G {S : Free → ℝ} {h : ℝ} (he : S (point h) = exp 1)
    (hs : ContDiffAt ℝ ω S (point h)) : ContDiffAt ℝ ω (G S) (point h) := by
  unfold G Zs
  fun_prop (disch := rw [he]; simp [point, priceBase, exp_ne_zero])

private theorem deriv_G {S : Free → ℝ} (hs : First S) {h : ℝ} (hh : h ∈ spanH) :
    deriv (fun t => G S (priceBase h, t)) (exp 1 * (h - 1)) ≠ 0 := by
  have hc : Tendsto (fun t : ℝ => (priceBase h, t))
      (𝓝 (exp 1 * (h - 1))) (𝓝 (point h)) := continuousAt_const.prodMk continuousAt_id
  have he : (fun t => G S (priceBase h, t)) =ᶠ[𝓝 (exp 1 * (h - 1))]
      (fun t => (exp 1)⁻¹ * (exp 1 + t) - h) := by
    filter_upwards [hc.eventually (hs h hh)] with t ht
    have h₀ : S (priceBase h, t) = exp 1 := by
      have hh₀ := ht.2
      simp [priceBase, Zs] at hh₀
      simpa [priceBase] using hh₀.symm
    unfold G
    rw [h₀]
    simp [priceBase]
  rw [he.deriv_eq]
  simp

private theorem second {S : Free → ℝ}
    (he : ∀ h ∈ spanH, S (point h) = exp 1) (hs : First S) :
    ∃ t : Params → ℝ, (∀ h ∈ spanH, t (priceBase h) = exp 1 * (h - 1)) ∧
      ∀ h ∈ spanH, ∀ᶠ u in 𝓝 (priceBase h),
        ContDiffAt ℝ ω t u ∧ G S (u, t u) = 0 := by
  have hc : IsCompact (priceBase '' spanH) :=
    isCompact_Icc.image (by unfold priceBase; fun_prop)
  obtain ⟨t, ht, hreg, _⟩ := Implicit.solve (n := ω) (F := G S)
    (a := fun u => exp 1 * (u.2.2 - 1)) (by decide) hc (by fun_prop)
    (by
      rintro _ ⟨h, hh, rfl⟩
      change G S (point h) = 0
      unfold G
      rw [he h hh]
      simp [point, priceBase]
      field_simp
      ring)
    (by rintro _ ⟨h, hh, rfl⟩; exact smooth_G (he h hh) (hs h hh).self_of_nhds.1)
    (by rintro _ ⟨h, hh, rfl⟩; exact deriv_G hs hh)
  exact ⟨t, fun h hh => ht ⟨h, hh, rfl⟩, fun h hh => hreg _ ⟨h, hh, rfl⟩⟩

end Single

open Single in
/-- A common analytic choice of the phase-S powers near the entire limiting graph,
including the endpoint with zero common power. -/
theorem exists_single_analytic :
    ∃ s t, Single s t ∧ ∀ h ∈ spanH, ∀ᶠ u in 𝓝 (priceBase h),
      ContDiffAt ℝ ω s u ∧ ContDiffAt ℝ ω t u := by
  obtain ⟨S, he, hs⟩ := first
  obtain ⟨t, hbase, ht⟩ := second he hs
  have hgraph (h : ℝ) (hh : h ∈ spanH) :
      Tendsto (fun u => (u, t u)) (𝓝 (priceBase h)) (𝓝 (point h)) := by
    unfold point
    rw [← hbase h hh]
    exact continuousAt_id.prodMk (ht h hh).self_of_nhds.1.continuousAt
  let s : Params → ℝ := fun u => S (u, t u)
  have han (h : ℝ) (hh : h ∈ spanH) :
      ∀ᶠ u in 𝓝 (priceBase h), ContDiffAt ℝ ω s u ∧ ContDiffAt ℝ ω t u := by
    filter_upwards [ht h hh, (hgraph h hh).eventually (hs h hh)] with u hu hp
    exact ⟨hp.1.comp u (contDiffAt_id.prodMk hu.1), hu.1⟩
  refine ⟨s, t, ⟨?_, ?_⟩, han⟩
  · intro h hh
    have hc : ContinuousAt (fun p : Free => S p + p.1.1 + p.2) (point h) :=
      ((hs h hh).self_of_nhds.1.continuousAt.add continuousAt_fst.fst).add continuousAt_snd
    have hn := hc.eventually_ne
      (show S (point h) + (point h).1.1 + (point h).2 ≠ 0 by
        rw [he h hh]; simpa [point, priceBase] using sum_ne hh)
    filter_upwards [ht h hh, (hgraph h hh).eventually (hs h hh),
      (hgraph h hh).eventually hn, han h hh] with u hu hp hne ha
    refine ⟨ha.1.of_le (by simp), ha.2.of_le (by simp), hp.2, ?_⟩
    rw [add_comm]
    exact eq_of_residual hne hu.2
  · intro h hh
    have hc : Tendsto (fun p : Plane => ((0 : ℝ), p))
        (𝓝 ((exp 1)⁻¹, h)) (𝓝 (priceBase h)) := continuousAt_const.prodMk continuousAt_id
    have hn : ∀ᶠ p : Plane in 𝓝 ((exp 1)⁻¹, h), p.1 ≠ 0 :=
      continuousAt_fst.eventually_ne (by simp)
    filter_upwards [hc.eventually (ht h hh),
      hc.eventually ((hgraph h hh).eventually (hs h hh)), hn] with p hu hp hne
    have hs₀ : S ((0, p), t (0, p)) = 1/p.1 := by
      have hh₀ := hp.2
      simp [Zs] at hh₀
      rw [hh₀]
      simp
    refine ⟨hs₀, ?_⟩
    have ht₀ := hu.2
    simp only [G, zero_mul, zero_div, sub_zero, add_zero, hs₀] at ht₀
    rw [eq_div_iff hne]
    field_simp at ht₀
    linarith

theorem exists_single : ∃ s t, Single s t := by
  obtain ⟨s, t, h, _⟩ := exists_single_analytic
  exact ⟨s, t, h⟩

end Six
