import Six.EulerSmooth
import Six.FineInformation

/-! A choice of the five small parameters on compact subintervals
above Euler's number. The bounds are independent of dimension. -/
noncomputable section
namespace Six.Euler

open Real Filter Topology FineInformation

variable {g P q ξ η r δ ρ : ℝ}

structure Window (g P q ξ η r δ ρ : ℝ) : Prop extends Smooth g r δ ρ where
  power : 0 ≤ P
  ref : q = x g P
  lower : g ≤ q
  upper : q ≤ 4097*g
  heat : 2*r ≤ η
  small : g ≤ η
  small' : η ≤ 1/5000
  gap : 0 < ξ
  gap' : ξ ≤ 1/8
  tiny : q ≤ ξ
  gain : ρ ≤ ξ/10000
  loss : 8194 * g * lossK r δ ξ ≤ 1
  terminal : exp 1 * (1+3*ξ) ≤ g^2*P * (1-2*η)

theorem Window.pos (h : Window g P q ξ η r δ ρ) : 0 < q := h.hg.trans_le h.lower

theorem Window.heat_small (h : Window g P q ξ η r δ ρ) : r < 1/8 := by
  linarith [h.heat,h.small']

theorem Window.gap_small (h : Window g P q ξ η r δ ρ) : ξ < 1 :=
  by linarith [h.gap']

theorem Window.one (h : Window g P q ξ η r δ ρ) : q ≤ 1 :=
  by linarith [h.gap',h.tiny]

theorem Window.absorb (h : Window g P q ξ η r δ ρ) : ρ*g ≤ 1/4 :=
  (mul_le_mul (by linarith [h.gain,h.gap'] : ρ ≤ 1/4)
    (by linarith [h.small,h.small'] : g ≤ 1) h.hg.le (by norm_num)).trans (by norm_num)

theorem Window.both (h : Window g P q ξ η r δ ρ) : A g q = g*B g P q := by
  rw [h.ref,A_fifth,B_fifth]
  ring

theorem Window.large (h : Window g P q ξ η r δ ρ) : 2 ≤ B g P q := by
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have hP := h.power
  have hg := h.hg
  have hη : 0 < η := hg.trans_le h.small
  have he' := mul_le_mul_of_nonneg_left (show 1 ≤ 1+3*ξ by linarith [h.gap])
    (exp_pos 1).le
  unfold B
  linarith only [h.terminal, he, he', hg, h.pos, show 0 ≤ g^2*P*η by positivity]

def tau (g B η : ℝ) := B*(1-2*η)*exp (-(1-2*η)*(1-g))

theorem Window.tau_ge (h : Window g P q ξ η r δ ρ) :
    1+3*ξ ≤ tau g (B g P q) η := by
  have hg := h.hg
  have hP := h.power
  have hq := h.pos
  have hu : 0 < 1-2*η := by linarith [h.small']
  have hu' : 1-2*η ≤ 1 := by linarith [h.small,hg]
  have hτ : -1 ≤ -(1-2*η)*(1-g) := by
    linarith only [hu',mul_nonneg hu.le hg.le]
  unfold tau
  calc
    _ ≤ g^2*P*(1-2*η)*exp (-1) := by
      rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos 1), mul_comm]
      exact h.terminal
    _ ≤ _ := by
      have hb : g^2 * P ≤ B g P q := by unfold B; linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right hb hu.le) (exp_le_exp.mpr hτ)
        (exp_pos _).le (by unfold B; positivity)

theorem Window.weight_ge (h : Window g P q ξ η r δ ρ) :
    1 ≤ weight g q ∧ lossK r δ ξ ≤ weight g q := by
  have hq := h.pos
  have hg := h.hg
  have hm : 1/2 ≤ 1 - g - (1+g)*q := by
    linarith only [h.small,h.small',h.gap',h.tiny,mul_le_mul_of_nonneg_left h.one hg.le]
  have hw : q ≤ 1/2 := by linarith [h.tiny,h.gap']
  have hu := mul_le_mul_of_nonneg_left h.upper (lossK_pos h.hr h.hd h.gap).le
  unfold weight
  rw [le_div_iff₀ hq, le_div_iff₀ hq]
  exact ⟨by linarith, by linarith only [h.loss,hu,hm]⟩

theorem Window.weight_le (h : Window g P q ξ η r δ ρ) : weight g q * g ≤ 1 := by
  have hq := h.pos
  have hg := h.hg
  rw [weight,div_mul_eq_mul_div,div_le_iff₀ hq]
  linarith only [h.lower, sq_nonneg g, show 0 < (1+g)*q*g by positivity]

theorem Window.error (h : Window g P q ξ η r δ ρ) :
    (4+4/ξ)*(2*ρ)+576*(g+η+ρ) ≤ 1 := by
  have hξ := h.gap
  have he : 4/ξ*ρ ≤ 4/10000 := by
    rw [div_mul_eq_mul_div]
    field_simp
    linarith [h.gain]
  linarith only [he,h.small,h.small',h.gap',h.gain]

/-- Selection of all parameters precedes the choice of the code. -/
theorem window_exists (ε : ℝ) (hε : 0 < ε) :
    ∃ ξ η r δ ρ : ℝ, ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ P : ℝ, 0 ≤ P →
      exp 1 + ε ≤ g^2*P → g^2*P ≤ 4097 → Window g P (x g P) ξ η r δ ρ := by
  let ξ := min (1/8) (ε/(8*exp 1))
  let η := min (1/5000) (ε/(4*(exp 1+ε)))
  let r := η/2
  let ρ := ξ/10000
  let δ := min 1 (r*ρ/(2*5001^2))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hη : 0 < η := by unfold η; positivity
  have hr : 0 < r := by unfold r; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hK := lossK_pos hr hd hξ
  have hη' : η ≤ 1/5000 := min_le_left _ _
  refine ⟨ξ,η,r,δ,ρ,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds hη),
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity : 0 < ξ/4097)),
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity : 0 < δ*r/5001)),
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity : 0 < 1/(8194*lossK r δ ξ)))]
    with g hg hgη hgξ hgδ hgK
  change 0 < g at hg
  change g < η at hgη
  intro P hP hl hu
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have heq : x g P = g*(g^2*P-1+g) := by unfold x; ring
  have hq₁ : g ≤ x g P := by
    rw [heq]
    exact le_mul_of_one_le_right hg.le (by linarith)
  have hq₂ : x g P ≤ 4097*g := by
    rw [heq,mul_comm (4097:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hg.le
  have hs : Smooth g r δ ρ := by
    refine ⟨hg,hr,hd,min_le_left _ _,hρ,?_,?_⟩
    · change g < δ*r/5001 at hgδ
      linarith
    · have hδ : δ ≤ r*ρ/(2*5001^2) := min_le_right _ _
      linarith
  refine ⟨hs,hP,rfl,hq₁,hq₂,by unfold r; linarith,hgη.le,hη',hξ,min_le_left _ _,
    ?_,le_refl _,?_,?_⟩
  · change g < ξ/4097 at hgξ
    linarith
  · change g < 1/(8194*lossK r δ ξ) at hgK
    linarith only [(lt_div_iff₀ (by positivity)).mp hgK]
  · have h1 := (le_div_iff₀ (by positivity : 0 < 8*exp 1)).mp
      (show ξ ≤ ε/(8*exp 1) from min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 4*(exp 1+ε))).mp
      (show η ≤ ε/(4*(exp 1+ε)) from min_le_right _ _)
    linarith only [h1,h2,hε,mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ 1-2*η)]

end Six.Euler
