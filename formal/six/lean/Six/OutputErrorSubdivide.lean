import Six.OutputError

/-! # Removing a quadratic remainder from a local entropy comparison

A uniform quadratic remainder vanishes on dyadic subdivision. The
argument uses neither a derivative nor continuity of the conditional
score or of the posterior law.
-/

noncomputable section
namespace Six.OutputError

open Set Real

private theorem halve {a b C : ℝ} {F : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → F y - F x ≤ C*(y-x)^2) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → F y - F x ≤ C/2*(y-x)^2 := by
  intro x hx y hy hxy
  let z := (x+y)/2
  have hxz : x ≤ z := by unfold z; linarith only [hxy]
  have hzy : z ≤ y := by unfold z; linarith only [hxy]
  have hz : z ∈ Icc a b := ⟨hx.1.trans hxz,hzy.trans hy.2⟩
  have h₁ := h x hx z hz hxz
  have h₂ := h z hz y hy hzy
  unfold z at h₁ h₂
  linarith only [h₁,h₂]

theorem subdivide {a b C : ℝ} {F : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → F y - F x ≤ C*(y-x)^2) :
    F b ≤ F a := by
  by_contra! hgt
  have hf (n : ℕ) : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      F y-F x ≤ C/2^n*(y-x)^2 := by
    induction n with
    | zero => simpa only [pow_zero,div_one] using h
    | succ n ih =>
      rw [pow_succ,← div_div]
      exact halve ih
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    (C*(b-a)^2/(F b-F a)) (by norm_num : (1:ℝ) < 2)
  have he := hf n a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)] at he
  rw [div_lt_iff₀ (sub_pos.mpr hgt)] at hn
  linarith only [he,hn]

theorem support_upper {a b C B : ℝ} {F : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      F y - F x ≤ B*(y-x) + C*(y-x)^2) :
    F b - F a ≤ B*(b-a) := by
  have he := subdivide (F := fun u => F u - B*u) (C := C) hab fun x hx y hy hxy => by
    linarith only [h x hx y hy hxy]
  linarith only [he]

theorem support_lower {a b C R : ℝ} {F : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      F x - F y ≤ 2*(x-y)*y*R + C*(x-y)^2) :
    (b^2-a^2)*R ≤ F b - F a := by
  have he := subdivide (F := fun u => u^2*R - F u) (C := C-R) hab fun x hx y hy hxy => by
    linarith only [h x hx y hy hxy]
  linarith only [he]

end Six.OutputError
