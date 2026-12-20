import Six.HeatBlocks

/-! Divergence and relative Fisher information for diagonal Gaussian
references. The proof adds the same independent variance to every
coordinate. Each scaled score component has a separate bound along
this path, with its own reference variance. -/

noncomputable section

namespace Six.HeatBlocks

open MeasureTheory ProbabilityTheory Letters Letters.Entropy Letters.ShiftLaw
open Finset Real FineRotation FineDiagonal Filter Set
open scoped RealInnerProductSpace Topology

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]

/-- Integrate each projected score bound along the heat path by
subtracting a primitive from the divergence. -/
private theorem integrate {f : ℝ → ℝ} {j : ℝ → κ → ℝ} {B : κ → ℝ}
    (hB : ∀ i, 0 < B i)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (-(∑ i, j t i)) t)
    (hj : ∀ t, 0 ≤ t → ∀ i, (B i + t)^2 * j t i ≤ (B i)^2 * j 0 i)
    (hl : Tendsto f atTop (𝓝 0)) :
    f 0 ≤ ∑ i, B i * j 0 i := by
  let c (i : κ) := (B i)^2 * j 0 i
  let g (t : ℝ) := f t - ∑ i, c i / (B i + t)
  have dg (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt g (-(∑ i, j t i) - ∑ i, - (c i / (B i + t)^2)) t := by
    refine (hd t ht).sub (HasDerivAt.fun_sum fun i _ => ?_)
    have hu : HasDerivAt (fun v => B i + v) 1 t := (hasDerivAt_id' t).const_add _
    have hp := add_pos_of_pos_of_nonneg (hB i) ht
    simpa only [zero_mul, mul_one, zero_sub, neg_div] using
      (hasDerivAt_const t (c i)).fun_div hu hp.ne'
  have hm : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (dg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (dg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(dg t ht').deriv, sum_neg_distrib, sub_nonneg, neg_le_neg_iff]
    apply sum_le_sum
    intro i _
    exact (le_div_iff₀' (sq_pos_of_pos (add_pos_of_pos_of_nonneg (hB i) ht'))).mpr (hj t ht' i)
  have hg : Tendsto g atTop (𝓝 0) := by
    have hu (i : κ) : Tendsto (fun t => c i / (B i + t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    simpa only [sum_const_zero, sub_zero] using hl.sub (tendsto_finsetSum univ fun i _ => hu i)
  have h0 : g 0 ≤ 0 := by
    apply ge_of_tendsto hg
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have he (i : κ) : c i / (B i + 0) = B i * j 0 i := by
    have hp := hB i
    unfold c
    field_simp
    ring
  simpa only [g, he, sub_nonpos] using h0

private theorem ref_limit {b s : ℝ} (hb : 0 < b+s) (hs : 0 < s) (u : ℝ) :
    Tendsto (fun t => log (b+(s+t)) + (u+(s+t))/(b+(s+t)) - 1 - log (s+t))
      atTop (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => s+t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h₂ : Tendsto (fun t : ℝ => b+(s+t)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ h₁
  have ha := ((tendsto_const_nhds (x := b)).div_atTop h₁).const_add 1
  have hu := (tendsto_const_nhds (x := u-b)).div_atTop h₂
  rw [add_zero] at ha
  have hl := (ha.log one_ne_zero).add hu
  rw [log_one, add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hp := add_pos_of_pos_of_nonneg hs ht
  have hq : 0 < b+(s+t) := by linarith
  rw [show 1+b/(s+t) = (b+(s+t))/(s+t) by field_simp; ring,
    log_div hq.ne' hp.ne']
  field_simp
  ring

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E) (q : Law ι) (x : ι → E)
    (Q S : κ → ℝ)

omit [Fintype ι] in
private theorem centers_limit :
    Tendsto (fun t => centers e x (fun k => S k + t)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hd (j : κ) : Tendsto (fun t : ℝ => (√(S j + t))⁻¹ •
      (InnerProductSpace.rankOne ℝ (e j) (e j) (x i))) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => S j + t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    simpa only [zero_smul, Pi.inv_apply, Function.comp_apply] using (tendsto_sqrt_atTop.comp ht).inv_tendsto_atTop.smul
      (tendsto_const_nhds (x := InnerProductSpace.rankOne ℝ (e j) (e j) (x i)))
  simpa only [centers, FineRotation.diag, _root_.sum_apply, _root_.smul_apply, Pi.zero_apply, sum_const_zero]
    using tendsto_finsetSum univ (fun j _ => hd j)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Both the Gaussian reference and the heat increase by t. The
divergence tends to zero as the added noise dominates the signal. -/
theorem D_limit (hs : ∀ i, 0 < S i) (hQ : ∀ i, 0 < Q i + S i) :
    Tendsto (fun t => D e q x Q (fun i => S i + t)) atTop (𝓝 0) := by
  have he : Tendsto (fun t => entropy q (centers e x (fun i => S i + t))) atTop
      (𝓝 (entropy q (0 : ι → E))) :=
    (InformationDerivative.differentiable_entropy q).continuous.continuousAt.tendsto.comp
      (centers_limit e x S)
  have hz : 2 * entropy q (0 : ι → E) =
      (Module.finrank ℝ E : ℝ) * (1 + log (2 * π)) := by
    rw [doubled_entropy_zero, log_mul (by positivity) (exp_pos _).ne', log_exp, add_comm]
  have hr := tendsto_finsetSum univ fun i _ => ref_limit (hQ i) (hs i) (energy e q x i)
  have h := (hr.sub (he.const_mul 2)).add_const ((Module.finrank ℝ E : ℝ) * (1 + log (2 * π)))
  rw [sum_const_zero, hz, zero_sub, neg_add_cancel] at h
  refine h.congr fun t => ?_
  rw [sum_sub_distrib, D, H]
  ring

variable {c t : ℝ}

omit [BorelSpace E] in
theorem J_nonneg (k : κ) : 0 ≤ J e q x Q S k :=
  sum_nonneg fun i _ => mul_nonneg (q.nonneg i) (integral_nonneg fun _ => sq_nonneg _)

theorem D_derivative_scalar (ht : 0 < t) (hQ : ∀ i, 0 < Q i + t) :
    HasDerivAt (fun v => D e q x Q (fun _ => v))
      (-(∑ k, J e q x Q (fun _ => t) k)) t := by
  simpa only [one_mul] using D_derivative e q x Q (T := fun v _ => v)
    (d := fun _ => 1) (fun _ => hasDerivAt_id' t) (fun _ => ht) hQ

theorem D_derivative_add (hs : ∀ i, 0 < S i) (hQ : ∀ i, 0 < Q i + S i) (ht : 0 ≤ t) :
    HasDerivAt (fun v => D e q x Q (fun i => S i + v))
      (-(∑ k, J e q x Q (fun i => S i + t) k)) t := by
  simpa only [one_mul] using D_derivative e q x Q (T := fun v i => S i + v)
    (d := fun _ => 1) (fun i => (hasDerivAt_id' t).const_add (S i))
    (fun i => add_pos_of_pos_of_nonneg (hs i) ht)
    (fun i => by rw [← add_assoc]; exact add_pos_of_pos_of_nonneg (hQ i) ht)

theorem D_nonneg (hs : ∀ i, 0 < S i) (hQ : ∀ i, 0 < Q i + S i) :
    0 ≤ D e q x Q S := by
  let f (t : ℝ) := D e q x Q (fun i => S i + t)
  have hd := fun t (ht : 0 ≤ t) => D_derivative_add e q x Q S hs hQ ht
  have ha : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [show deriv f t = _ from (hd t (interior_subset ht)).deriv]
    exact neg_nonpos.mpr (sum_nonneg fun i _ => J_nonneg _ _ _ _ _ _)
  have hz : f 0 = D e q x Q S := by simp only [f, add_zero]
  rw [← hz]
  apply le_of_tendsto (D_limit e q x Q S hs hQ)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  exact ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu

/-- Gaussian logarithmic Sobolev inequality with the full diagonal
weight. Each reference variance must be positive, while the reference
offset Q may have either sign. -/
theorem D_le_weighted_J (hs : ∀ i, 0 < S i) (hQ : ∀ i, 0 < Q i + S i) :
    D e q x Q S ≤ ∑ k, (Q k + S k) * J e q x Q S k := by
  let j (t : ℝ) (i : κ) := J e q x Q (fun i => S i + t) i
  have hj (t : ℝ) (ht : 0 ≤ t) (i : κ) :
      (Q i + S i + t)^2 * j t i ≤ (Q i + S i)^2 * j 0 i := by
    simp only [j, add_zero, add_assoc]
    exact FineDiagonal.monotone_of_pos e q x Q S (fun k => S k + t) i
      (hQ i) hs (fun _ => le_add_of_nonneg_right ht)
  simpa only [j, add_zero] using integrate (B := fun i => Q i + S i) (j := j) hQ
    (fun _ ht => D_derivative_add e q x Q S hs hQ ht) hj (D_limit e q x Q S hs hQ)

theorem D_le_mul_J (hs : ∀ i, 0 < S i) (hQ : ∀ i, 0 < Q i + S i)
    (hc : ∀ i, Q i + S i ≤ c) :
    D e q x Q S ≤ c * ∑ k, J e q x Q S k := by
  rw [mul_sum]
  exact (D_le_weighted_J e q x Q S hs hQ).trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hc i) (J_nonneg e q x Q S i))

/-- Uniform extra heat contracts the divergence at the rate set by
the largest initial reference variance. -/
theorem contraction (hs : ∀ i, 0 < S i) (hQ : ∀ i, 0 < Q i + S i)
    (hc : ∀ i, Q i + S i ≤ c) (ht : 0 ≤ t) :
    (c+t) * D e q x Q (fun i => S i + t) ≤ c * D e q x Q S := by
  let f (r : ℝ) := (c+r) * D e q x Q (fun i => S i + r)
  have df (r : ℝ) (hr : 0 ≤ r) : HasDerivAt f
      (1 * D e q x Q (fun i => S i + r) + (c+r) * -(∑ k, J e q x Q (fun i => S i + r) k)) r :=
    ((hasDerivAt_id' r).const_add c).fun_mul (D_derivative_add e q x Q S hs hQ hr)
  have ha : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun r hr => (df r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (df r (interior_subset hr)).differentiableAt.differentiableWithinAt
    intro r hr
    have hr' : 0 ≤ r := interior_subset hr
    rw [(df r hr').deriv, one_mul, mul_neg, ← sub_eq_add_neg, sub_nonpos]
    refine D_le_mul_J e q x Q _ (fun i => add_pos_of_pos_of_nonneg (hs i) hr') ?_ ?_
    · intro i
      rw [← add_assoc]
      exact add_pos_of_pos_of_nonneg (hQ i) hr'
    · intro i
      rw [← add_assoc]
      exact add_le_add_left (hc i) r
  simpa only [f, add_zero] using ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

end Six.HeatBlocks
