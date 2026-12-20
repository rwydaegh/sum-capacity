import Six.CutLoss

/-!
# Common contraction of two finite words

Diagonalize the sum of the two centered covariance operators. In each
direction that exceeds the cutoff, apply the same rank-one change to
both words. Its energy saving pays for the loss in output entropy.
-/

noncomputable section
namespace Six

open Letters.Channel InnerProductSpace Finset Real
open scoped RealInnerProductSpace

variable {n : ℕ}

namespace Word

variable (x y : Word n)

/-- Covariance before multiplying by the scaled power factor g.
Every word has mean zero by construction. -/
def cov : Space n →L[ℝ] Space n :=
  ∑ i, x.p.prob i • rankOne ℝ (x.X i) (x.X i)

theorem cov_apply (z : Space n) :
    x.cov z = ∑ i, x.p.prob i • (⟪x.X i, z⟫ • x.X i) := by
  simp only [cov, sum_apply, smul_apply, rankOne_apply]

theorem cov_inner (v w : Space n) :
    ⟪v, x.cov w⟫ = ∑ i, x.p.prob i * (⟪v, x.X i⟫ * ⟪w, x.X i⟫) := by
  rw [cov_apply, inner_sum]
  exact sum_congr rfl fun i _ => by
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm w,
      mul_comm (inner ℝ w _)]

theorem cov_symmetric : x.cov.IsSymmetric := by
  intro v w
  change ⟪x.cov v, w⟫ = ⟪v, x.cov w⟫
  rw [real_inner_comm w, cov_inner, cov_inner]
  exact sum_congr rfl fun _ _ => by rw [mul_comm (inner ℝ w _)]

theorem cov_sq (v : Space n) :
    ⟪v, x.cov v⟫ = ∑ i, x.p.prob i * ⟪v, x.X i⟫ ^ 2 := by
  simp only [cov_inner, sq]

theorem cov_nonneg (v : Space n) : 0 ≤ ⟪v, x.cov v⟫ := by
  rw [cov_sq]
  exact sum_nonneg fun i _ => mul_nonneg (x.p.nonneg i) (sq_nonneg _)

theorem cov_change {F : Space n →L[ℝ] Space n} (hF : F.IsSymmetric) (z : Space n) :
    (x.apply F).cov z = F (x.cov (F z)) := by
  rw [cov_apply, cov_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  change x.p.prob i • (⟪F (x.X i), z⟫ • F (x.X i)) = _
  rw [hF.apply_clm, map_smul, map_smul]

theorem apply_join (a : ℝ) (F : Space n →L[ℝ] Space n) :
    (x.join y a).apply F = (x.apply F).join (y.apply F) a := by
  have he : F ∘ (x.join y a).X =
      fun p => F (x.X p.1) + a • F (y.X p.2) := by
    funext p
    change F (x.X p.1 + a • y.X p.2) = _
    rw [map_add, map_smul]
  unfold Word.apply
  congr 1

end Word

namespace CutLoss

variable {v : Space n} {r : ℝ}

theorem symmetric (v : Space n) (r : ℝ) : (T v r).IsSymmetric := by
  intro x y
  change ⟪T v r x, y⟫ = ⟪x, T v r y⟫
  simp only [T_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v]
  ring

theorem norm_sq (hv : ‖v‖ = 1) (r : ℝ) (z : Space n) :
    ‖T v r z‖ ^ 2 = ‖z‖ ^ 2 - (1 - r ^ 2) * ⟪v, z⟫ ^ 2 := by
  rw [T_apply, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm v z, norm_smul, norm_smul, hv, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  ring

theorem contraction (hv : ‖v‖ = 1) (hr : 0 < r) (hr' : r ≤ 1) (z : Space n) :
    ‖T v r z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq hv]
  exact sub_le_self _ (mul_nonneg (by nlinarith) (sq_nonneg _))

theorem energy (x : Word n) (hv : ‖v‖ = 1) (r : ℝ) :
    (x.apply (T v r)).energy = x.energy - (1 - r ^ 2) * ⟪v, x.cov v⟫ := by
  rw [Word.energy, Word.energy, Word.cov_sq, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change x.p.prob i * ‖T v r (x.X i)‖ ^ 2 = _
  rw [norm_sq hv]
  ring

theorem basis_scale (e : OrthonormalBasis (Fin n) ℝ (Space n)) (i j : Fin n) (r : ℝ) :
    T (e i) r (e j) = (if j = i then r else 1) • e j := by
  rw [T_apply]
  by_cases h : j = i
  · subst j
    rw [e.inner_eq_one, one_smul, ite_eq_left rfl, sub_smul, one_smul, add_sub_cancel]
  · rw [e.orthonormal.2 (Ne.symm h), zero_smul, smul_zero, add_zero, ite_eq_right h, one_smul]

end CutLoss

namespace Cutoff

variable {g α : ℝ} (x y : Word n)

/-- At a power k in one eigendirection, the saved charge pays the
entropy loss for both receivers. The factor is one below the cutoff. -/
theorem factor (hα : 0 < α) (k : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ g * (r ^ 2 * k) ≤ 2 / α ∧
      0 ≤ 4 * log r + α * g * (1 - r ^ 2) * k := by
  by_cases hk : g * k ≤ 2 / α
  · exact ⟨1, one_pos, le_rfl, by simpa using hk, by simp⟩
  let c := α * g * k / 2
  have hc : 1 < c := by
    have h := (div_lt_iff₀ hα).mp (lt_of_not_ge hk)
    unfold c
    linarith
  have hc0 := one_pos.trans hc
  let r := (√c)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr hc.le)
  have he : c * r ^ 2 = 1 := by
    unfold r
    rw [inv_pow, sq_sqrt hc0.le, mul_inv_cancel₀ hc0.ne']
  refine ⟨r, hr, hr', ?_, ?_⟩
  · apply (le_div_iff₀ hα).mpr
    unfold c at he
    linarith only [he]
  · have hl : log r = -(log c / 2) := by unfold r; rw [log_inv, log_sqrt hc0.le]
    have hb := log_le_sub_one_of_pos hc0
    rw [hl]
    unfold c at he hb ⊢
    linarith only [he, hb]

/-- Covariance of two words with independent centered draws. -/
def jointCov := x.cov + y.cov

theorem jointCov_symmetric : (jointCov x y).IsSymmetric :=
  x.cov_symmetric.add y.cov_symmetric

theorem jointCov_change {F : Space n →L[ℝ] Space n} (hF : F.IsSymmetric) (z : Space n) :
    jointCov (x.apply F) (y.apply F) z = F (jointCov x y (F z)) := by
  simp only [jointCov, add_apply, map_add, Word.cov_change _ hF]

variable (e : OrthonormalBasis (Fin n) ℝ (Space n)) (k : Fin n → ℝ)

def Diagonal : Prop := ∀ i, jointCov x y (e i) = k i • e i

theorem diagonal_change (he : Diagonal x y e k) (i : Fin n) (r : ℝ) :
    Diagonal (x.apply (CutLoss.T (e i) r)) (y.apply (CutLoss.T (e i) r)) e
      (fun j => (if j = i then r else 1) ^ 2 * k j) := by
  intro j
  rw [jointCov_change _ _ (CutLoss.symmetric _ _), CutLoss.basis_scale, map_smul,
    he j, map_smul, map_smul, CutLoss.basis_scale, smul_smul, smul_smul]
  congr 1
  ring

theorem diagonal_energy (he : Diagonal x y e k) (i : Fin n) :
    ⟪e i, x.cov (e i)⟫ + ⟪e i, y.cov (e i)⟫ = k i := by
  have h := he i
  rw [jointCov, add_apply] at h
  rw [← inner_add_right, h, real_inner_smul_right, e.inner_eq_one, mul_one]

/-- For a single eigendirection, the two positive entropy terms cost
at most minus four log r. The clean entropies can only help. -/
theorem step (he : Diagonal x y e k) (i : Fin n) (a b : ℝ)
    (hg : 0 < g) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hcost : 0 ≤ 4 * log r + α * g * (1 - r ^ 2) * k i) :
    Φ a b g α x y ≤ Φ a b g α (x.apply (CutLoss.T (e i) r)) (y.apply (CutLoss.T (e i) r)) := by
  have hv := e.norm_eq_one i
  have ha := CutLoss.lower (x.join y a) (e i) hv hg hr hr'
  have hb := CutLoss.lower (y.join x b) (e i) hv hg hr hr'
  have hx := CutLoss.upper x (e i) hv one_pos hr hr'
  have hy := CutLoss.upper y (e i) hv one_pos hr hr'
  rw [Word.apply_join] at ha hb
  rw [← diagonal_energy x y e k he i] at hcost
  unfold Φ raw
  rw [CutLoss.energy x hv, CutLoss.energy y hv]
  linarith only [ha, hb, hx, hy, hcost]

/-- Process an arbitrary finite collection of eigendirections. The
diagonalization remains valid after every step. -/
theorem iterate (he : Diagonal x y e k) (a b : ℝ) (hg : 0 < g) (hα : 0 < α)
    (s : Finset (Fin n)) :
    ∃ (F : Space n →L[ℝ] Space n) (d : Fin n → ℝ),
      (∀ z, ‖F z‖ ≤ ‖z‖) ∧ Φ a b g α x y ≤ Φ a b g α (x.apply F) (y.apply F) ∧
      Diagonal (x.apply F) (y.apply F) e d ∧ ∀ i ∈ s, g * d i ≤ 2 / α := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨ContinuousLinearMap.id ℝ _, k, fun _ => le_rfl, le_rfl, he, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨F, d, hF, hΦ, hd, hs⟩ := ih
    obtain ⟨r, hr, hr', hnew, hcost⟩ := factor (g := g) hα (d i)
    have hstep := step (x.apply F) (y.apply F) e d hd i a b hg hr hr' hcost
    have hgain := hΦ.trans hstep
    have hdiag := diagonal_change (x.apply F) (y.apply F) e d hd i r
    refine ⟨(CutLoss.T (e i) r).comp F, fun j => (if j = i then r else 1) ^ 2 * d j,
      fun z => (CutLoss.contraction (e.norm_eq_one i) hr hr' (F z)).trans (hF z),
      hgain, hdiag, ?_⟩
    intro j hj
    by_cases h : j = i
    · subst j
      simpa using hnew
    · simpa only [ite_eq_right h, one_pow, one_mul] using hs j ((mem_insert.mp hj).resolve_left h)

/-- The coordinate bounds imply the same quadratic form bound in every
direction. This includes the zero-dimensional space. -/
theorem bounded (he : Diagonal x y e k) (hb : ∀ i, g * k i ≤ 2 / α) (z : Space n) :
    g * (⟪z, x.cov z⟫ + ⟪z, y.cov z⟫) ≤ (2 / α) * ‖z‖ ^ 2 := by
  have hs := jointCov_symmetric x y
  rw [← inner_add_right]
  change g * ⟪z, jointCov x y z⟫ ≤ _
  rw [← e.sum_inner_mul_inner z (jointCov x y z), ← e.sum_sq_inner_right z, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← hs.apply_clm (e i), he i, real_inner_smul_left, real_inner_comm (e i) z]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _))

end Cutoff

/-- A common contraction enforces the scaled covariance cutoff for two
independent centered finite words without reducing their penalized
entropy difference. Neither cross gain needs a sign restriction. -/
theorem cutoff (x y : Word n) (a b : ℝ) {g α : ℝ} (hg : 0 < g) (hα : 0 < α) :
    ∃ T : Space n →L[ℝ] Space n, ‖T‖ ≤ 1 ∧
      Φ a b g α x y ≤ Φ a b g α (x.apply T) (y.apply T) ∧
      ∀ z, g * (⟪z, (x.apply T).cov z⟫ + ⟪z, (y.apply T).cov z⟫) ≤ (2 / α) * ‖z‖ ^ 2 := by
  let d : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  have hs := Cutoff.jointCov_symmetric x y
  let e := hs.eigenvectorBasis d
  let k := hs.eigenvalues d
  have he : Cutoff.Diagonal x y e k := fun i => hs.apply_eigenvectorBasis d i
  obtain ⟨T, f, hT, hΦ, hf, hb⟩ := Cutoff.iterate x y e k he a b hg hα univ
  refine ⟨T, ?_, hΦ, Cutoff.bounded _ _ e f hf (fun i => hb i (mem_univ i))⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  simpa only [one_mul] using hT z

/-- A common contraction also preserves any individual energy budgets. -/
theorem Word.energy_apply_le (x : Word n) {F : Space n →L[ℝ] Space n} (hF : ‖F‖ ≤ 1) :
    (x.apply F).energy ≤ x.energy := by
  apply Finset.sum_le_sum
  intro i _
  have hn : ‖F (x.X i)‖ ≤ ‖x.X i‖ :=
    (F.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hF (norm_nonneg _)).trans_eq (one_mul _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (x.p.nonneg i)

/-- The scaled sum of the two covariance operators is bounded by a
common scalar multiple of the identity. -/
def Capped (g κ : ℝ) (x y : Word n) : Prop :=
  ∀ z, g * (⟪z, x.cov z⟫ + ⟪z, y.cov z⟫) ≤ κ * ‖z‖ ^ 2

open Filter Letters.Operational

variable {a b g α P Q w κ : ℝ}

/-- The price converse may be restricted to pairs satisfying both the
original energy budgets and a fixed directional power bound. -/
theorem price_budgets_cutoff (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 0 < g)
    (hα : 0 < α) (hκ : 2 / α ≤ κ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hword : ∀ᶠ n : ℕ in atTop, ∀ x y : Word n,
      x.energy ≤ n * (g * P) → y.energy ≤ n * (g * Q) → Capped g κ x y →
      Φ a b g α x y ≤ n * w) :
    sumCapacity a b P Q ≤ -log g + α * (g ^ 2 * (P + Q) / 2) + w / 2 := by
  refine price_budgets ha hb hg hα.le hP hQ ?_
  filter_upwards [hword] with n hn
  intro x y hx hy
  obtain ⟨T, hT, hΦ, hcap⟩ := cutoff x y a b hg hα
  exact hΦ.trans (hn _ _ ((x.energy_apply_le hT).trans hx) ((y.energy_apply_le hT).trans hy)
    (fun z => (hcap z).trans (mul_le_mul_of_nonneg_right hκ (sq_nonneg _))))

/-- For equal powers it suffices to estimate the price on centered
pairs satisfying the common cutoff, with no power constraints. -/
theorem price_cutoff (ha : a ^ 2 = g) (hb : b ^ 2 = g) (hg : 0 < g)
    (hα : 0 < α) (hκ : 2 / α ≤ κ) (hP : 0 ≤ P)
    (hword : ∀ n : ℕ, 0 < n → ∀ x y : Word n, Capped g κ x y → Φ a b g α x y ≤ n * w) :
    sumCapacity a b P P ≤ -log g + α * (g ^ 2 * P) + w / 2 := by
  apply price ha hb hg hα.le hP
  intro n hn x y
  obtain ⟨T, _, hΦ, hcap⟩ := cutoff x y a b hg hα
  exact hΦ.trans (hword n hn (x.apply T) (y.apply T)
    (fun z => (hcap z).trans (mul_le_mul_of_nonneg_right hκ (sq_nonneg _))))

end Six
