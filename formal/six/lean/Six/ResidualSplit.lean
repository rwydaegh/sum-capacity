import Six.SyncGradient
import Six.LabelClass
import Six.HeatBlocksContraction

/-!
# Splitting the residual divergence in one posterior class

Increase the heat only in the coordinates outside E. Their scaled
relative Fisher information decreases, and in the limit they carry
no signal. This gives a bound for the cost of retaining these
coordinates in terms of their scores at any earlier heat.
-/

noncomputable section
namespace Six.ResidualSplit

open Letters Letters.Entropy Letters.ShiftLaw Letters.InformationDerivative
open Finset MeasureTheory Real Filter FineRotation FineDiagonal HeatBlocks
open scoped RealInnerProductSpace Topology

variable {ι κ H : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : OrthonormalBasis κ ℝ H) (p : Law ι) (V : ι → H)
    (Q : κ → ℝ) [DecidableEq κ] (E : Finset κ)
    {r t δ : ℝ}

private def keep : ι → H := fun i => diag e (fun l => if l ∈ E then 1 else 0) (V i)

omit [Fintype ι] in
private theorem keep_inner (k : κ) (i : ι) :
    ⟪e k, keep e V E i⟫ = if k ∈ E then ⟪e k, V i⟫ else 0 := by
  simp only [keep, diag_inner, ite_mul, one_mul, zero_mul]

private theorem keep_energy (k : κ) (hk : k ∈ E) :
    energy e p (keep e V E) k = energy e p V k := by
  simp only [energy, keep_inner, ite_eq_left hk]

private theorem keep_center :
    keep e (center p V) E = center p (keep e V E) := by
  funext i
  simp only [keep, center, map_sub, map_sum, map_smul]

private def path (t u : ℝ) (k : κ) := if k ∈ E then t else t + u

omit [Fintype κ] in
private theorem path_le {u : ℝ} (hu : 0 ≤ u) (k : κ) : t ≤ path E t u k := by
  unfold path
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right hu

omit [Fintype ι] in
private theorem path_limit :
    Tendsto (fun u => centers e V (path E t u)) atTop
      (𝓝 (centers e (keep e V E) (fun _ => t))) := by
  have he : centers e (keep e V E) (fun _ => t) =
      fun i => diag e (fun k => if k ∈ E then (√t)⁻¹ else 0) (V i) := by
    funext i
    apply e.repr.injective
    ext k
    simp only [OrthonormalBasis.repr_apply_apply, centers, diag_inner, keep_inner]
    split <;> simp
  rw [he]
  apply tendsto_pi_nhds.mpr
  intro i
  have hs (k : κ) : Tendsto (fun u => (√(path E t u k))⁻¹) atTop
      (𝓝 (if k ∈ E then (√t)⁻¹ else 0)) := by
    by_cases hk : k ∈ E
    · simp only [path, ite_eq_left hk]
      exact tendsto_const_nhds
    · simp only [path, ite_eq_right hk]
      have h : Tendsto (fun u : ℝ => t + u) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_id
      exact (tendsto_sqrt_atTop.comp h).inv_tendsto_atTop
  have hd (k : κ) := (hs k).smul
    (tendsto_const_nhds (x := InnerProductSpace.rankOne ℝ (e k) (e k) (V i)))
  simpa only [centers, FineRotation.diag, _root_.sum_apply, _root_.smul_apply]
    using tendsto_finsetSum univ (fun k _ => hd k)

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

private def standardized (W : ι → H) :=
  (∑ k, energy e p W k) - 2 * entropy p W +
    (Module.finrank ℝ H : ℝ) * (1 + log (2 * π))

omit [DecidableEq κ] in
private theorem zero_eq (S : κ → ℝ) (hs : ∀ i, 0 < S i) :
    D e p V (fun _ => 0) S = standardized e p (centers e V S) := by
  have he (k : κ) : log (0 + S k) + (energy e p V k + S k) / (0 + S k) - 1 =
      log (S k) + energy e p (centers e V S) k := by
    rw [zero_add, energy_centers e p V S k (hs k), add_div, div_self (hs k).ne']
    ring
  simp only [D, HeatBlocks.H, he, sum_add_distrib, standardized]
  ring

private theorem zero_limit (ht : 0 < t) :
    Tendsto (fun u => D e p V (fun _ => 0) (path E t u)) atTop
      (𝓝 (D e p (keep e V E) (fun _ => 0) (fun _ => t))) := by
  rw [zero_eq e p _ _ (fun _ => ht)]
  have hc : Continuous (standardized e p) := by
    unfold standardized
    have hc := (differentiable_entropy p (E := H)).continuous
    exact ((continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_const.inner (continuous_apply i)).pow 2)).sub
        (continuous_const.mul hc)).add continuous_const
  refine (hc.continuousAt.tendsto.comp (path_limit e V E (t := t))).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  exact (zero_eq e p V _ fun k => ht.trans_le (path_le E hu k)).symm

omit [DecidableEq κ] in
/-- At zero reference offset the scaled score is the explained
second moment. Dropping the posterior variance bounds it by energy. -/
theorem score_le_energy (hr : 0 < r) (k : κ) :
    r^2 * J e p V (fun _ => 0) (fun _ => r) k ≤ energy e p V k := by
  have hm : 0 ≤ MMSE.M e p V (fun _ => r) k := by
    apply integral_nonneg
    intro y
    refine mul_nonneg (pdf_pos _ _ _).le ?_
    rw [MMSE.cov_centered]
    refine sum_nonneg fun i _ => ?_
    rw [mul_assoc, ← sq]
    exact mul_nonneg (post_nonneg _ _ _ _) (sq_nonneg _)
  rw [SyncGradient.M_eq e p V _ k hr] at hm
  rw [J_eq e p V _ _ k hr (by simpa using hr), zero_add]
  have h : r^2 * (F e p V (fun _ => r) k - 2/r + (energy e p V k + r)/r^2) =
      energy e p V k - (r - r^2 * F e p V (fun _ => r) k) := by
    field_simp
    ring
  exact h.trans_le (sub_le_self _ hm)

omit [DecidableEq κ] in
/-- Start the score comparison at arbitrarily small heat. -/
theorem score_le_correlation (hr : 0 < r) (hδ : 0 ≤ δ)
    (hz : ∑ i, p.prob i • V i = 0)
    (hc : Heat.Correlation p (centers e V (fun _ => r)) δ) (k : κ) :
    r^2 * J e p V (fun _ => 0) (fun _ => r) k ≤ δ * energy e p V k := by
  have hl : Tendsto (fun l : ℝ => (δ + (1-δ)*l) * energy e p V k)
      (𝓝[>] 0) (𝓝 (δ * energy e p V k)) := by
    have h : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, add_zero] using
      ((h.const_mul (1-δ)).const_add δ).mul_const (energy e p V k)
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with l hl hl'
  have hl₀ : 0 < l := hl
  have hl₁ : l ≤ 1 := le_of_lt hl'
  have h := FineDiagonal.factor e p V (fun _ => 0) (fun _ => l*r) (fun _ => r) k
    le_rfl (fun _ => mul_pos hl₀ hr) (fun _ => hr)
    (fun _ => (div_le_iff₀ hr).mpr le_rfl) hl₁ hδ hz hc
  simp only [zero_add] at h
  have hpos : 0 ≤ δ + (1-δ)*l := by
    rw [show δ + (1-δ)*l = l + (1-l)*δ by ring]
    exact add_nonneg hl₀.le (mul_nonneg (sub_nonneg.mpr hl₁) hδ)
  exact h.trans (mul_le_mul_of_nonneg_left (score_le_energy e p V (mul_pos hl₀ hr) k) hpos)

private theorem path_deriv (ht : 0 < t) (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun v => D e p V (fun _ => 0) (path E t v))
      (-(∑ k ∈ Eᶜ, J e p V (fun _ => 0) (path E t u) k)) u := by
  let d (k : κ) := if k ∈ E then (0 : ℝ) else 1
  have hd (k : κ) : HasDerivAt (fun v => path E t v k) (d k) u := by
    by_cases hk : k ∈ E
    · simp only [path, d, ite_eq_left hk]
      exact hasDerivAt_const _ _
    · simp only [path, d, ite_eq_right hk]
      exact (hasDerivAt_id' u).const_add t
  have hs (k : κ) := ht.trans_le (path_le E hu k)
  refine (D_derivative e p V (fun _ => 0) (T := path E t) hd hs
    (fun k => by simpa only [zero_add] using hs k)).congr_deriv ?_
  rw [← sum_add_sum_compl E]
  have h₁ : ∑ k ∈ E, d k * J e p V (fun _ => 0) (path E t u) k = 0 :=
    sum_eq_zero fun k hk => by rw [show d k = 0 from ite_eq_left hk, zero_mul]
  rw [h₁, zero_add]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [show d k = 1 from ite_eq_right (mem_compl.mp hk), one_mul]

private theorem zero_split (hr : 0 < r) (hrt : r ≤ t) (c : ℝ)
    (hb : ∀ k ∈ Eᶜ, r^2 * J e p V (fun _ => 0) (fun _ => r) k ≤ c * energy e p V k) :
    D e p V (fun _ => 0) (fun _ => t) ≤
      D e p (keep e V E) (fun _ => 0) (fun _ => t) +
        c / t * ∑ k ∈ Eᶜ, energy e p V k := by
  have ht := hr.trans_le hrt
  let C := c * ∑ k ∈ Eᶜ, energy e p V k
  let f (u : ℝ) := D e p V (fun _ => 0) (path E t u) - C / (t+u)
  have hd (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt f (-(∑ k ∈ Eᶜ, J e p V (fun _ => 0) (path E t u) k) -
        -(C/(t+u)^2)) u := by
    refine (path_deriv e p V E ht u hu).sub ?_
    have hp := add_pos_of_pos_of_nonneg ht hu
    simpa only [zero_mul, mul_one, zero_sub, neg_div] using
      (hasDerivAt_const u C).fun_div ((hasDerivAt_id' u).const_add t) hp.ne'
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    intro u hu
    have hu' : 0 ≤ u := interior_subset hu
    rw [(hd u hu').deriv, sub_nonneg, neg_le_neg_iff,
      le_div_iff₀' (sq_pos_of_pos (add_pos_of_pos_of_nonneg ht hu'))]
    unfold C
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have h := FineDiagonal.monotone e p V (fun _ => 0) (fun _ => r) (path E t u) k
      le_rfl (fun _ => hr) (fun j => hrt.trans (path_le E hu' j))
    rw [zero_add, zero_add, show path E t u k = t + u from ite_eq_right (mem_compl.mp hk)] at h
    exact h.trans (hb k hk)
  have hl : Tendsto f atTop (𝓝 (D e p (keep e V E) (fun _ => 0) (fun _ => t))) := by
    have hp : Tendsto (fun u : ℝ => t + u) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    simpa only [sub_zero] using
      (zero_limit e p V E ht).sub ((tendsto_const_nhds (x := C)).div_atTop hp)
  have h₀ : f 0 ≤ D e p (keep e V E) (fun _ => 0) (fun _ => t) := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu using
      hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  have hp : path E t 0 = fun _ => t := by funext k; simp [path]
  rw [show f 0 = D e p V (fun _ => 0) (fun _ => t) - C/t by
    unfold f; rw [hp, add_zero], sub_le_iff_le_add] at h₀
  rwa [div_mul_eq_mul_div]

private theorem reference_cancel (hQ : ∀ k ∈ Eᶜ, Q k = 0) :
    D e p V Q (fun _ => t) - D e p (keep e V E) Q (fun _ => t) =
      D e p V (fun _ => 0) (fun _ => t) -
        D e p (keep e V E) (fun _ => 0) (fun _ => t) := by
  unfold D
  conv_lhs => rw [sub_sub_sub_comm, ← sum_sub_distrib]
  conv_rhs => rw [sub_sub_sub_comm, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ E
  · rw [keep_energy e p V E k hk, sub_self, sub_self]
  · rw [hQ k (mem_compl.mpr hk)]

/-- The coefficient is the bound for explained energy at any
earlier heat, divided by the observation variance. -/
theorem split (hr : 0 < r) (hrt : r ≤ t) (hQ : ∀ k ∈ Eᶜ, Q k = 0) (c : ℝ)
    (hb : ∀ k ∈ Eᶜ, r^2 * J e p (center p V) (fun _ => 0) (fun _ => r) k ≤
      c * energy e p (center p V) k) :
    D e p (center p V) Q (fun _ => t) ≤
      D e p (center p (fun i => diag e (fun l => if l ∈ E then 1 else 0) (V i)))
        Q (fun _ => t) + c / t * ∑ k ∈ Eᶜ, energy e p (center p V) k := by
  have he := reference_cancel e p (center p V) Q E (t := t) hQ
  have h := zero_split e p (center p V) E hr hrt c hb
  rw [keep_center] at he h
  unfold keep at he h
  rw [← sub_le_iff_le_add', he, sub_le_iff_le_add']
  exact h

theorem warm (ht : 0 < t) (hQ : ∀ k ∈ Eᶜ, Q k = 0) :
    D e p (center p V) Q (fun _ => t) ≤
      D e p (center p (fun i => diag e (fun l => if l ∈ E then 1 else 0) (V i)))
        Q (fun _ => t) + 1 / t * ∑ k ∈ Eᶜ, energy e p (center p V) k := by
  apply split e p V Q E ht le_rfl hQ 1
  intro k _
  rw [one_mul]
  exact score_le_energy e p _ ht k

/-- An optimal label gives the factor δ/(1+δ) at every heat t ≥ r. -/
theorem of_noGain (hQ : ∀ k ∈ Eᶜ, Q k = 0) (hr : 0 < r) (hrt : r ≤ t) (hd : 0 < δ)
    (ho : Label.NoGain (fun i => (√r)⁻¹ • V i) (1+δ) p) :
    D e p (center p V) Q (fun _ => t) ≤
      D e p (center p (fun i => diag e (fun l => if l ∈ E then 1 else 0) (V i)))
        Q (fun _ => t) + δ / (1+δ) / t * ∑ k ∈ Eᶜ, energy e p (center p V) k := by
  have hz : ∑ i, p.prob i • center p V i = 0 := by
    simp only [center, smul_sub, sum_sub_distrib, ← sum_smul, p.total, one_smul, sub_self]
  have hc : Heat.Correlation p (centers e (center p V) (fun _ => r)) (δ / (1+δ)) := by
    have he : centers e (center p V) (fun _ => r) =
        fun i => (√r)⁻¹ • V i - (√r)⁻¹ • (∑ j, p.prob j • V j) := by
      funext i
      simp only [centers, diag_const, center, smul_sub]
    rw [he]
    simpa only [add_sub_cancel_left] using
      Label.NoGain.heat_correlation (Label.NoGain.translate ho ((√r)⁻¹ • (∑ j, p.prob j • V j)))
        (lt_add_of_pos_right 1 hd)
  exact split e p V Q E hr hrt hQ (δ / (1+δ))
    (fun k _ => score_le_correlation e p _ hr (by positivity) hz hc k)

theorem unit (hQ : ∀ k ∈ Eᶜ, Q k = 0) (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < δ)
    (ho : Label.ClassBounds V r (1+δ) p) :
    D e p (center p V) Q (fun _ => 1) ≤
      D e p (center p (fun i => diag e (fun l => if l ∈ E then 1 else 0) (V i)))
        Q (fun _ => 1) + δ * ∑ k ∈ Eᶜ, energy e p (center p V) k := by
  have h := of_noGain e p V Q E hQ hr hr1 hd ho.noGain
  rw [div_one] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_self hd.le (le_add_of_nonneg_right hd.le))
    (sum_nonneg fun _ _ => sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (sq_nonneg _))))

end Six.ResidualSplit
