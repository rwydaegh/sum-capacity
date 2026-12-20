import Letters.FourProfiles
import Letters.Approximation

/-! Compactness and rate backoff at one common length.
A is the space of pilot tuples. A test chooses its positive and subtracted
entropy profiles and their physical coefficients. The channel can change
all these coefficients after the finite list has been selected. -/
noncomputable section
namespace Letters.Uniform
open FourProfiles Approximation

structure Test where
  i : Fin 4
  j : Fin 4
  u : Coeff
  v : Coeff

def Test.eval (T : Test) (f : Profile) := row f T.i T.j T.u T.v

structure Tests where
  a : Test
  b : Test
  c : Test
  d : Test

def Tests.eval (T : Tests) (f : Profile) : Four :=
  ⟨T.a.eval f, T.b.eval f, T.c.eval f, T.d.eval f⟩

variable {A : Type*} {f : A → Profile} {power : A → Coeff} {a b : A} {t : ℝ}

theorem erodes (h : Matches f power t a b) (T : Tests) :
    (T.eval (f a)).Erodes (T.eval (f b)) (2*t) := by
  have he (r : Test) : r.eval (f a) ≤ r.eval (f b) + 2*t := by
    exact sub_le_iff_le_add'.mp (abs_lt.mp (h.row_error r.i r.j r.u r.v)).2.le
  exact ⟨he _, he _, he _, he _⟩

/-- An attainable code, the pilot split, and the loss under Gaussian
smoothing. Rates R are ordinary, the code rate r is doubled. -/
structure Original (T : Tests) (p : Profile) (R r K J t : ℝ) : Prop where
  nearby : R - t ≤ r/2
  pilot : ∃ (x : Four) (I e : ℝ), Pilot x r K J I e t ∧
    e ≤ Real.log (1+t) ∧ x.Erodes (T.eval p) (Real.log (1+t))

theorem one_receiver {T : Tests} {R r K J : ℝ} {y : Four}
    (ht : 0 ≤ t) (h : Matches f power t a b)
    (ho : Original T (f a) R r K J t)
    (hs : (T.eval (f b)).Erodes y (Real.log (1+4*t))) :
    0 ≤ K ∧ K ≤ r ∧ (tests (r-K) K J).Erodes y (9*t) := by
  obtain ⟨x,I,e,hp,he,hj⟩ := ho.pilot
  have h₁ := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+t)
  have h₂ := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+4*t)
  have hb := hp.split.trans ((hj.trans (erodes h T)).trans hs)
  refine ⟨hp.K_nonneg, hp.K_le, ?_⟩
  constructor
  · linarith only [hb.a,he,h₁,h₂]
  · linarith only [hb.b,he,h₁,h₂]
  · linarith only [hb.c,he,h₁,h₂]
  · linarith only [hb.d,he,h₁,h₂]

/-- For any channel-specific tests, use the same b in all eight rows. -/
theorem deliver {T₁ T₂ : Tests} {y : Rows} {R₁ R₂ r₁ r₂ K₁ K₂ ε : ℝ}
    (ht : 0 ≤ t) (hε : 10*t ≤ ε) (h : Matches f power t a b)
    (h₁ : Original T₁ (f a) R₁ r₁ K₁ K₂ t)
    (h₂ : Original T₂ (f a) R₂ r₂ K₂ K₁ t)
    (hs : (T₁.eval (f b)).Erodes (first y) (Real.log (1+4*t)))
    (hs' : (T₂.eval (f b)).Erodes (second y) (Real.log (1+4*t)))
    (hy : (first y).Nonneg) (hy' : (second y).Nonneg) :
    ∃ q : Rates, y.Allows q ∧ q.pair = (max (R₁-ε) 0, max (R₂-ε) 0) := by
  obtain ⟨hk₁, hl₁, u⟩ := one_receiver ht h h₁ hs
  obtain ⟨hk₂, hl₂, v⟩ := one_receiver ht h h₂ hs'
  have hδ : 0 ≤ 9*t := by linarith
  obtain ⟨a₁, b₁, c₁, d₁⟩ := u.clipped hy (sub_nonneg.mpr hl₁) hk₁ hk₂ hδ
  obtain ⟨a₂, b₂, c₂, d₂⟩ := v.clipped hy' (sub_nonneg.mpr hl₂) hk₂ hk₁ hδ
  have hr : y.Allows ⟨clip (9*t) (r₁-K₁), clip (9*t) K₁, clip (9*t) (r₂-K₂), clip (9*t) K₂⟩ :=
    ⟨⟨clip_nonneg _ _,clip_nonneg _ _,clip_nonneg _ _,clip_nonneg _ _⟩,
      a₁,b₁,c₁,d₁,a₂,b₂,c₂,d₂⟩
  have hh {R r K : ℝ} (hc : R-t ≤ r/2) :
      2 * max (R-ε) 0 ≤ clip (9*t) (r-K) + clip (9*t) K := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply max_le
    · unfold clip
      linarith [le_max_left (r-K-9*t) (0:ℝ), le_max_left (K-9*t) (0:ℝ)]
    · rw [mul_zero]; exact add_nonneg (clip_nonneg _ _) (clip_nonneg _ _)
  obtain ⟨q,hq,hq₁,hq₂⟩ := exact_pair hr
    (mul_nonneg (by norm_num) (le_max_right _ _)) (mul_nonneg (by norm_num) (le_max_right _ _))
    (hh (K := K₁) h₁.nearby) (hh (K := K₂) h₂.nearby)
  refine ⟨q,hq,Prod.ext ?_ ?_⟩ <;> simp only [Rates.pair] <;> linarith

/-- A single finite list is chosen before all physical coefficients and targets.
The smoothed models and scaling estimates are supplied by the analytic proof. -/
theorem common_dimension (n : A → ℕ) {B ε : ℝ}
    (hn : ∀ a, 0 < n a)
    (hrep : ∀ a k, 0 < k → ∃ b, n b = n a * k ∧ f b = f a ∧ power b = power a)
    (ht : 0 < t) (ht' : t ≤ 1) (hε : 10*t ≤ ε)
    (hf : ∀ a i p, |f a i p| ≤ B) (hp : ∀ a j, |power a j| ≤ B)
    (hosc : ∀ a i p q, |f a i p - f a i q| ≤ oscillation t p q) :
    ∃ (d : ℕ) (s : Finset A), 0 < d ∧ (∀ b ∈ s, n b = d) ∧
    ∀ a, ∃ b ∈ s, Matches f power t a b ∧
      ∀ (T₁ T₂ : Tests) (R₁ R₂ r₁ r₂ K₁ K₂ : ℝ) (y : Rows),
        Original T₁ (f a) R₁ r₁ K₁ K₂ t → Original T₂ (f a) R₂ r₂ K₂ K₁ t →
        (T₁.eval (f b)).Erodes (first y) (Real.log (1+4*t)) →
        (T₂.eval (f b)).Erodes (second y) (Real.log (1+4*t)) →
        (first y).Nonneg → (second y).Nonneg →
        ∃ q : Rates, y.Allows q ∧ q.pair = (max (R₁-ε) 0, max (R₂-ε) 0) := by
  obtain ⟨d,s,hd,hs,h⟩ := FourProfiles.finite_one_length f power n hn hrep ht ht' hf hp hosc ht
  refine ⟨d,s,hd,hs,?_⟩
  intro a
  obtain ⟨b,hb,h'⟩ := h a
  refine ⟨b,hb,h',?_⟩
  intro T₁ T₂ R₁ R₂ r₁ r₂ K₁ K₂ y h₁ h₂ hs₁ hs₂ hy₁ hy₂
  exact deliver ht.le hε h' h₁ h₂ hs₁ hs₂ hy₁ hy₂

end Letters.Uniform
