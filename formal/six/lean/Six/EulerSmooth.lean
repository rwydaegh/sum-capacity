import Six.EulerDecay
import Six.FineCorrelation

/-! A short interval of length g suffices for the residual
divergence estimate. All constants are uniform in dimension. -/

noncomputable section
namespace Six.Euler
open Letters Letters.ShiftLaw Label Real Set

variable {n : ℕ} {a b g q r δ ρ s t y : ℝ}

/-- The correlation is at most δ at observation variance r or higher.
The resulting divergence at that variance is at most ρ g times its
initial value. -/
structure Smooth (g r δ ρ : ℝ) : Prop where
  hg : 0 < g
  hr : 0 < r
  hd : 0 < δ
  hd' : δ ≤ 1
  hρ : 0 < ρ
  early : 5001*g ≤ δ*r
  rate : 2*5001^2*δ ≤ r*ρ

theorem short_score (u : Word n) (hg : 0 < g) (hq : 0 ≤ q) (ht : 0 < t) :
    ∃ s ∈ Ioo t (t+g), g*Heat.J u.p u.X s (q+s) ≤ u.D t (q+t) := by
  let D (s : ℝ) := Heat.D u.p u.X s (q+s)
  let J (s : ℝ) := Heat.J u.p u.X s (q+s)
  have hd (s : ℝ) (hs : s ∈ Icc t (t+g)) : HasDerivAt D (-J s) s := by
    have hs' := ht.trans_le hs.1
    exact Heat.D_derivative u.p u.X hs' (by positivity)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope D (fun s => -J s)
    (lt_add_of_pos_right t hg)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  rw [add_sub_cancel_left, eq_div_iff hg.ne'] at he
  refine ⟨s, hs, ?_⟩
  have he' : 0 ≤ D (t+g) := by
    rw [show D (t+g) = u.D (t+g) (q+(t+g)) from u.D_eq_heat.symm]
    exact u.D_nonneg (by positivity) (by positivity)
  change g*J s ≤ _
  rw [u.D_eq_heat]
  change g*J s ≤ D t
  linarith only [he,he']

theorem Smooth.decay (h : Smooth g r δ ρ) (u : Word n)
    (hq : 0 ≤ q) (ht : 0 < t) (hqt : q+t ≤ 5000*g)
    (hy : r ≤ y) (hm : Heat.Correlation u.p (units (√y) u.X) δ) :
    u.D y (q+y) ≤ ρ*g*u.D t (q+t) := by
  have hg := h.hg
  have hd := h.hd
  have hr := h.hr
  have hρ := h.hρ
  have hy' := hr.trans_le hy
  obtain ⟨s,hs,hj⟩ := short_score u hg hq ht
  have hs' := ht.trans hs.1
  have hqs : q+s ≤ 5001*g := by linarith [hs.2]
  have hsmall : s ≤ δ*y := by
    linarith [h.early, mul_le_mul_of_nonneg_left hy hd.le]
  have hsy : s ≤ y := hsmall.trans (mul_le_of_le_one_left hy'.le h.hd')
  have hf := Heat.fine_delta u.p u.X hq hs' hsy hd.le u.centered hm
  have hD := Heat.D_le_mul_J u.p u.X hy' (show 0 < q+y by positivity)
  have hJ := Heat.J_nonneg u.p u.X hs' (show 0 < q+s by positivity)
  have hcoef : (δ+s/y)*(q+s)^2 ≤ (q+y)*(ρ*g)*g := by
    calc
      _ ≤ (2*δ)*(5001*g)^2 := by
        have hδ : s/y ≤ δ := (div_le_iff₀ hy').mpr hsmall
        exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hqs 2)
          (sq_nonneg _) (by positivity)
      _ = 2*5001^2*δ*g^2 := by ring
      _ ≤ (q+y)*ρ*g^2 := by
        exact mul_le_mul_of_nonneg_right (h.rate.trans
          (mul_le_mul_of_nonneg_right (by linarith : r ≤ q+y) hρ.le)) (sq_nonneg _)
      _ = _ := by ring
  rw [u.D_eq_heat]
  apply (mul_le_mul_iff_right₀ (show 0 < q+y by positivity)).mp
  linarith only [mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ q+y), hf,
    mul_le_mul_of_nonneg_right hcoef hJ,
    mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (q+y)*(ρ*g))]

variable {α β : Type} [Fintype α] [Fintype β]

theorem class_correlation (u : Word n) (p : Split u.p α) (hd : 0 < δ)
    (hn : ∀ i, NoGain (units (√r) u.X) (1+δ) (p.post i)) (i : α) :
    Heat.Correlation (u.fiber p i).p (units (√r) (u.fiber p i).X) δ := by
  have he : units (√r) (u.fiber p i).X =
      fun j => units (√r) u.X j - (√r)⁻¹ • u.μ p i := by
    funext j
    simp only [units, Word.fiber, smul_sub]
  rw [he]
  exact NoGain.delta (NoGain.translate (hn i) ((√r)⁻¹ • u.μ p i)) hd

theorem Smooth.clean (h : Smooth g r δ ρ) (u v : Word n)
    (p : Split u.p α) (p' : Split v.p β)
    (ha : a^2 = g) (hq : 0 ≤ q) (h1 : q ≤ 1) (h2 : q ≤ 4097*g)
    (hn : ∀ i, NoGain (units (√r) u.X) (1+δ) (p.post i)) :
    u.condD p r q ≤ ρ*g*(u.pairD v p p' a g q + (1+q)*v.condD p' 1 q) := by
  have hg := h.hg
  have hρ := h.hρ
  have hb : q+(g*(1+q)+g) ≤ 5000*g := by
    linarith [mul_le_mul_of_nonneg_left h1 hg.le]
  have hx := u.pairD_replace v p p' ha hg hq hg
  rw [div_self hg.ne', one_mul] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ρ*g))
  unfold Word.condD
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm, add_comm r q, add_comm (g*(1+q)+g) q]
  exact mul_le_mul_of_nonneg_left (h.decay _ hq (by positivity) hb le_rfl
    (class_correlation u p h.hd hn i)) (p.weight.nonneg i)

theorem Smooth.clean_sum (h : Smooth g r δ ρ) (u v : Word n)
    (p : Split u.p α) (p' : Split v.p β)
    (ha : a^2 = g) (hb : b^2 = g) (hq : 0 ≤ q) (h1 : q ≤ 1) (h2 : q ≤ 4097*g)
    (hr : r ≤ 1) (hρg : ρ*g ≤ 1/4)
    (hn : ∀ i, NoGain (units (√r) u.X) (1+δ) (p.post i))
    (hn' : ∀ i, NoGain (units (√r) v.X) (1+δ) (p'.post i)) :
    u.condD p r q + v.condD p' r q ≤
      2*ρ*g*(u.pairD v p p' a g q + v.pairD u p' p b g q) := by
  have hc := add_le_add (h.clean u v p p' ha hq h1 h2 hn) (h.clean v u p' p hb hq h1 h2 hn')
  have hd := add_le_add (condD_anti u p hq h.hr hr) (condD_anti v p' hq h.hr hr)
  have he := add_nonneg (condD_nonneg u p hq one_pos) (condD_nonneg v p' hq one_pos)
  have hf : ρ*g*(1+q) ≤ 1/2 := by
    exact (mul_le_mul hρg (by linarith : 1+q ≤ 2) (by positivity)
      (by norm_num)).trans (by norm_num)
  linarith only [hc, hd, mul_le_mul_of_nonneg_right hf he]

theorem Smooth.late (h : Smooth g r δ ρ) (u : Word n)
    (hq : 0 ≤ q) (hA : q+g ≤ 5000*g) (hy : r ≤ y) (ht : y ≤ t)
    (hm : Heat.Correlation u.p (units (√y) u.X) δ) :
    u.D t (q+t) ≤ ρ*g*u.D g (q+g) := by
  have hp := h.hr.trans_le hy
  refine le_trans ?_ (h.decay u hq h.hg hA hy hm)
  apply (mul_le_mul_iff_right₀ (show 0 < q+y by positivity)).mp
  have ht' := hp.trans_le ht
  exact (mul_le_mul_of_nonneg_right (add_le_add_right ht q)
    (u.D_nonneg ht' (by positivity))).trans (u.D_contraction hq hp ht)

end Six.Euler
