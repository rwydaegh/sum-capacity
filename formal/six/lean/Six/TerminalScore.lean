import Six.HeatBlocksContraction

/-!
# Entropy cost of retaining a block of coordinates

Increase the heat on S while keeping its complement fixed. In the
limit the standardized signal vanishes on S. Integrating each score
component separately gives its own reference variance as a weight.
-/

noncomputable section
namespace Six.TerminalScore

open Letters Letters.Entropy Finset MeasureTheory Real Filter
open FineRotation FineDiagonal HeatBlocks
open scoped RealInnerProductSpace Topology

variable {ι κ H : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : OrthonormalBasis κ ℝ H) (p : Law ι) (V : ι → H)
    (Q : κ → ℝ) [DecidableEq κ] (S : Finset κ) (T : κ → ℝ)

private def path (u : ℝ) (k : κ) := if k ∈ S then T k + u else T k

omit [Fintype κ] in
private theorem path_le {u : ℝ} (hu : 0 ≤ u) (k : κ) : T k ≤ path S T u k := by
  unfold path
  split
  · exact le_add_of_nonneg_right hu
  · exact le_rfl

private def mask (i : ι) := diag e (fun l => if l ∈ S then 0 else 1) (V i)
private def offset (k : κ) := if k ∈ S then 0 else Q k

omit [Fintype ι] in
private theorem centers_limit :
    Tendsto (fun u => centers e V (path S T u)) atTop (𝓝 (centers e (mask e V S) T)) := by
  have he : centers e (mask e V S) T =
      fun i => diag e (fun k => if k ∈ S then 0 else (√(T k))⁻¹) (V i) := by
    funext i
    apply e.repr.injective
    ext k
    simp only [OrthonormalBasis.repr_apply_apply, centers, mask, diag_inner]
    split <;> simp
  rw [he]
  apply tendsto_pi_nhds.mpr
  intro i
  have hs (k : κ) : Tendsto (fun u => (√(path S T u k))⁻¹) atTop
      (𝓝 (if k ∈ S then 0 else (√(T k))⁻¹)) := by
    by_cases hk : k ∈ S
    · simp only [path, ite_eq_left hk]
      have h : Tendsto (fun u : ℝ => T k + u) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_id
      exact (tendsto_sqrt_atTop.comp h).inv_tendsto_atTop
    · simp only [path, ite_eq_right hk]
      exact tendsto_const_nhds
  have hd (k : κ) := (hs k).smul
    (tendsto_const_nhds (x := InnerProductSpace.rankOne ℝ (e k) (e k) (V i)))
  simpa only [centers, FineRotation.diag, _root_.sum_apply, _root_.smul_apply]
    using tendsto_finsetSum univ (fun k _ => hd k)

private def cross (b s u : ℝ) := log (b+s) + (u+s)/(b+s) - 1 - log s

private theorem cross_limit {b s : ℝ} (hb : 0 < b+s) (hs : 0 < s) (u : ℝ) :
    Tendsto (fun v => cross b (s+v) u) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun v : ℝ => s+v) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h₂ : Tendsto (fun v : ℝ => b+(s+v)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ h₁
  have ha := ((tendsto_const_nhds (x := b)).div_atTop h₁).const_add 1
  have hu := (tendsto_const_nhds (x := u-b)).div_atTop h₂
  rw [add_zero] at ha
  have hl := (ha.log one_ne_zero).add hu
  rw [log_one, add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  have hp := add_pos_of_pos_of_nonneg hs hv
  have hq : 0 < b+(s+v) := by linarith
  rw [show 1+b/(s+v) = (b+(s+v))/(s+v) by field_simp; ring,
    log_div hq.ne' hp.ne', cross]
  field_simp
  ring

private theorem reference_limit (ht : ∀ l, 0 < T l) (hq : ∀ l, 0 < Q l + T l) (l : κ) :
    Tendsto (fun v => cross (Q l) (path S T v l) (energy e p V l)) atTop
      (𝓝 (cross (offset Q S l) (T l) (energy e p (mask e V S) l))) := by
  by_cases hl : l ∈ S
  · have he : energy e p (mask e V S) l = 0 := by
      simp [energy, mask, diag_inner, hl]
    have hz : cross 0 (T l) 0 = 0 := by
      simp only [cross, zero_add, div_self (ht l).ne']
      ring
    simp only [offset, path, ite_eq_left hl, he, hz]
    exact cross_limit (hq l) (ht l) _
  · simp only [path, offset, ite_eq_right hl, energy, mask, diag_inner, one_mul]
    exact tendsto_const_nhds

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [DecidableEq κ] in
private theorem formula :
    D e p V Q T = (∑ l, cross (Q l) (T l) (energy e p V l)) -
      2 * entropy p (centers e V T) + (Module.finrank ℝ H : ℝ) * (1 + log (2 * π)) := by
  unfold D HeatBlocks.H cross
  rw [sum_sub_distrib (f := fun l => log (Q l + T l) +
    (energy e p V l + T l)/(Q l + T l) - 1) (g := fun l => log (T l))]
  ring

private theorem divergence_limit (ht : ∀ l, 0 < T l) (hq : ∀ l, 0 < Q l + T l) :
    Tendsto (fun v => D e p V Q (path S T v)) atTop
      (𝓝 (D e p (mask e V S) (offset Q S) T)) := by
  have he : Tendsto (fun v => entropy p (centers e V (path S T v))) atTop
      (𝓝 (entropy p (centers e (mask e V S) T))) :=
    (InformationDerivative.differentiable_entropy p).continuous.continuousAt.tendsto.comp
      (centers_limit e V S T)
  have hc := tendsto_finsetSum univ fun l _ => reference_limit e p V Q S T ht hq l
  simp_rw [formula]
  exact (hc.sub (he.const_mul 2)).add_const _

private theorem path_deriv (ht : ∀ l, 0 < T l) (hq : ∀ l, 0 < Q l + T l)
    (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun v => D e p V Q (path S T v))
      (-(∑ k ∈ S, J e p V Q (path S T u) k)) u := by
  let d (k : κ) := if k ∈ S then (1 : ℝ) else 0
  have hd (k : κ) : HasDerivAt (fun v => path S T v k) (d k) u := by
    by_cases hk : k ∈ S
    · simp only [path, d, ite_eq_left hk]
      exact (hasDerivAt_id' u).const_add _
    · simp only [path, d, ite_eq_right hk]
      exact hasDerivAt_const _ _
  refine (D_derivative e p V Q (T := path S T) hd
    (fun k => (ht k).trans_le (path_le S T hu k))
    (fun k => (hq k).trans_le (add_le_add_right (path_le S T hu k) _))).congr_deriv ?_
  rw [← sum_add_sum_compl S]
  have h₁ : ∑ k ∈ Sᶜ, d k * J e p V Q (path S T u) k = 0 :=
    sum_eq_zero fun k hk => by rw [show d k = 0 from ite_eq_right (mem_compl.mp hk), zero_mul]
  rw [h₁, add_zero]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [show d k = 1 from ite_eq_left hk, one_mul]

/-- Diagonal conditional logarithmic Sobolev inequality. The noise
variances and the total reference variances must be positive. -/
theorem weighted (ht : ∀ l, 0 < T l) (hq : ∀ l, 0 < Q l + T l) :
    let loss := D e p V Q T -
      D e p (fun i => diag e (fun l => if l ∈ S then 0 else 1) (V i))
        (fun l => if l ∈ S then 0 else Q l) T
    0 ≤ loss ∧ loss ≤ ∑ l ∈ S, (Q l + T l) * J e p V Q T l := by
  let f (u : ℝ) := D e p V Q (path S T u)
  let L := D e p (mask e V S) (offset Q S) T
  have h₀ : f 0 = D e p V Q T := by
    have h : path S T 0 = T := by funext l; simp [path]
    unfold f
    rw [h]
  have hl : Tendsto f atTop (𝓝 L) := divergence_limit e p V Q S T ht hq
  have hd := path_deriv e p V Q S T ht hq
  constructor
  · have hm : AntitoneOn f (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
      intro u hu
      rw [show deriv f u = _ from (hd u (interior_subset hu)).deriv]
      exact neg_nonpos.mpr (sum_nonneg fun k _ => J_nonneg e p V Q _ k)
    change 0 ≤ D e p V Q T - L
    rw [← h₀, sub_nonneg]
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu using
      hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  · let c (l : κ) := (Q l + T l)^2 * J e p V Q T l
    let g (u : ℝ) := f u - ∑ l ∈ S, c l / (Q l + T l + u)
    have dg (u : ℝ) (hu : 0 ≤ u) :
        HasDerivAt g (-(∑ k ∈ S, J e p V Q (path S T u) k) -
          ∑ l ∈ S, -(c l / (Q l + T l + u)^2)) u := by
      refine (hd u hu).sub (HasDerivAt.fun_sum fun l _ => ?_)
      have hp := add_pos_of_pos_of_nonneg (hq l) hu
      have hv : HasDerivAt (fun v => Q l + T l + v) 1 u := (hasDerivAt_id' u).const_add _
      simpa only [zero_mul, mul_one, zero_sub, neg_div] using
        (hasDerivAt_const u (c l)).fun_div hv hp.ne'
    have hm : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun u hu => (dg u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (dg u (interior_subset hu)).differentiableAt.differentiableWithinAt
      intro u hu
      have hu' : 0 ≤ u := interior_subset hu
      rw [(dg u hu').deriv, sum_neg_distrib, sub_nonneg, neg_le_neg_iff]
      refine sum_le_sum fun l hls => ?_
      rw [le_div_iff₀' (sq_pos_of_pos (add_pos_of_pos_of_nonneg (hq l) hu')), add_assoc]
      have h := FineDiagonal.monotone_of_pos e p V Q T (path S T u) l
        (hq l) ht (path_le S T hu')
      rw [show path S T u l = T l + u from ite_eq_left hls] at h
      exact h
    have hg : Tendsto g atTop (𝓝 L) := by
      have hu (l : κ) : Tendsto (fun u => c l / (Q l + T l + u)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
      simpa only [sum_const_zero, sub_zero] using hl.sub (tendsto_finsetSum S fun l _ => hu l)
    have hg₀ : g 0 ≤ L := by
      apply ge_of_tendsto hg
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu using
        hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    have he (l : κ) : c l / (Q l + T l + 0) = (Q l + T l) * J e p V Q T l := by
      have hp := hq l
      unfold c
      rw [add_zero]
      field_simp
    simp only [g, h₀, he, sub_le_iff_le_add] at hg₀
    exact sub_le_iff_le_add'.mpr hg₀

/-- Unit-heat divergence of the full reading minus the divergence
of the reading with the coordinates in S replaced by pure noise. -/
def T1 :=
  D e p V Q (fun _ => 1) -
    D e p (fun i => diag e (fun l => if l ∈ S then 0 else 1) (V i))
      (fun l => if l ∈ S then 0 else Q l) (fun _ => 1)

theorem unit {p₀ : ℝ} (hQ : ∀ l, 0 ≤ Q l) (hc : ∀ l ∈ S, Q l ≤ p₀) :
    0 ≤ T1 e p V Q S ∧ T1 e p V Q S ≤
      (1+p₀) * ∑ l ∈ S, J e p V Q (fun _ => 1) l := by
  have h := weighted e p V Q S (fun _ => 1) (fun _ => one_pos)
    (fun l => add_pos_of_nonneg_of_pos (hQ l) one_pos)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (J_nonneg e p V Q _ l)
  rw [add_comm]
  exact add_le_add_right (hc l hl) _

end Six.TerminalScore
