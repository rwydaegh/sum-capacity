import Six.Curve
import Six.Near

/-! The two stationary references stay in a common neighborhood over the
whole interval of mixture fractions. The price bound is independent of
the fraction, including at the pure endpoints. -/
noncomputable section

namespace Six.Curve

open Real Filter Set
open scoped Topology

variable {α h z r s t : Plane → ℝ} {δ : ℝ}

private theorem initial_bounds (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    1 ≤ h0 θ ∧ h0 θ ≤ exp 1-1 ∧
    1/2 < h0 θ/(1-(exp 1)⁻¹)-1 ∧ h0 θ/(1-(exp 1)⁻¹)-1 < 2 ∧
    exp 1*(h0 θ-1) < 3 := by
  have he := exp_one_gt_two
  have hp := exp_pos 1
  have he' := exp_one_lt_three
  have hd : 0 < 2-θ := by linarith [hθ.2]
  have hw : 2*(1-θ)/(2-θ) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith [hθ.2]) hd.le, (div_le_iff₀ hd).mpr (by linarith [hθ.1])⟩
  have hl := log_pos (show 1 < exp 1-1 by linarith)
  have hlo : 1 ≤ h0 θ := one_le_exp (mul_nonneg hw.1 hl.le)
  have hhi : h0 θ ≤ exp 1-1 :=
    (le_log_iff_exp_le (by linarith : 0 < exp 1-1)).mp
      (mul_le_of_le_one_left hl.le hw.2)
  have hpos : 0 < 1-(exp 1)⁻¹ := by
    rw [sub_pos, ← one_div, div_lt_one hp]
    linarith
  have hden : h0 θ/(1-(exp 1)⁻¹) = h0 θ * exp 1 / (exp 1-1) := by
    rw [show 1-(exp 1)⁻¹ = (exp 1-1)/exp 1 by rw [sub_div, div_self hp.ne', one_div]]
    rw [div_div_eq_mul_div]
  refine ⟨hlo, hhi, ?_, ?_, ?_⟩
  · rw [hden, lt_sub_iff_add_lt, lt_div_iff₀ (by linarith : 0 < exp 1-1)]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
    have hv : exp 1 * (1-(exp 1)⁻¹) = exp 1-1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hp.ne']
    linarith only [hv, hhi, mul_lt_mul_of_pos_right he' hpos]
  · nlinarith [mul_lt_mul_of_pos_left (show h0 θ-1 < 1 by linarith) hp]

private theorem uniform_close {f : Plane → ℝ} (hδ : 0 < δ)
    (hf : ∀ θ ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (mixBase θ)) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ θ ∈ Icc (0:ℝ) 1, |f (g,θ) - f (0,θ)| < δ := by
  obtain ⟨B,hB,h⟩ := uniform_error hf
  filter_upwards [h, nhdsWithin_le_nhds (gt_mem_nhds (div_pos hδ hB))] with g hg hsmall
  exact fun θ hθ => (hg θ hθ).trans_lt ((lt_div_iff₀' hB).mp hsmall)

theorem middle_near (C : Curve α h z r s t) (hδ : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ θ ∈ Icc (0:ℝ) 1,
      Near δ g (α (g,θ)) (h (g,θ)) (z (g,θ)) (r (g,θ)) (s (g,θ)) (t (g,θ)) := by
  have H := fun θ hθ => (C.regular θ hθ).self_of_nhds
  filter_upwards [C.admissible, uniform_close hδ (fun θ hθ => (H θ hθ).1),
    uniform_close hδ (fun θ hθ => (H θ hθ).2.1),
    uniform_close hδ (fun θ hθ => (H θ hθ).2.2.1),
    uniform_close hδ (fun θ hθ => (H θ hθ).2.2.2.2.1),
    uniform_close (by norm_num : (0:ℝ) < 1/4) (fun θ hθ => (H θ hθ).2.2.2.1),
    uniform_close zero_lt_one (fun θ hθ => (H θ hθ).2.2.2.2.2.1)] with g A ha hh hz hs hr ht
  intro θ hθ
  obtain ⟨ha₀, hh₀, hz₀, hr₀, hs₀, ht₀⟩ := (C.initial θ hθ).self_of_nhds
  obtain ⟨hl,hu,hlr,hur,hut⟩ := initial_bounds θ hθ
  have hH := abs_lt.mp (hh θ hθ)
  have hR := abs_lt.mp (hr θ hθ)
  have hT := abs_lt.mp (ht θ hθ)
  rw [hh₀] at hH
  rw [hr₀] at hR
  rw [ht₀] at hT
  exact ⟨(A.tie θ hθ).toStationary, by simpa only [ha₀] using ha θ hθ,
    by simpa only [hz₀] using hz θ hθ, by simpa only [hs₀] using hs θ hθ,
    by linarith only [hH.1,hl], by linarith only [hH.2,hu], by linarith only [hR.1,hlr],
    by linarith only [hR.2,hur], A.t_nonneg θ hθ, by linarith only [hT.2,hut]⟩

theorem middle_edge (C : Curve α h z r s t) (hδ : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ θ ∈ Icc (0:ℝ) 1,
      Near δ g (α (g,θ)) (h (g,θ)) (z (g,θ)) (r (g,θ)) (s (g,θ)) (t (g,θ)) ∧
      -√g/2 ≤ WA g (α (g,θ)) (h (g,θ)) (z (g,θ)) (r (g,θ)) := by
  obtain ⟨B,hB,hb⟩ := C.price_bound
  filter_upwards [C.middle_near hδ, hb, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity : 0 < 1/(4*B^2)))] with g hn hp hg hsmall
  change 0 < g at hg
  have ht : 2*(B*g) ≤ √g := by
    apply Real.le_sqrt (by positivity) hg.le |>.mpr
    have hs := (lt_div_iff₀ (by positivity : 0 < 4*B^2)).mp hsmall
    linarith only [mul_le_mul_of_nonneg_right hs.le hg.le]
  intro θ hθ
  exact ⟨hn θ hθ, by linarith only [(abs_le.mp (hp θ hθ).1).1, ht]⟩

end Six.Curve
