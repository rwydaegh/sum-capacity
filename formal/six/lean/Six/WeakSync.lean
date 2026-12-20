import Six.Operational
import Six.WeakSquare
import Letters.InformationDerivative
import Letters.GaussianBlock

/-!
The one-block comparison with arbitrary positive noise and reference
power. Use the amplitude of the second input in noise-one units as
the path parameter. This includes zero as an ordinary endpoint.
-/

noncomputable section
namespace Six.WeakSync

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
open Letters.ShiftLaw MeasureTheory Real
open scoped RealInnerProductSpace

variable {n : ℕ} (v w : Word n) {t M τ : ℝ}

/-- The drop in the Gaussian reference term. -/
def offset (M t : ℝ) := log (1 + t^2 * M) - t^2 * M / (1 + t^2 * M)

def level (M τ t : ℝ) := exp (offset M t / 2) * (√τ)⁻¹

def cost (n : ℕ) (M E t : ℝ) := n * offset M t + t^2 / (1 + t^2 * M) * E

def centers (M τ t : ℝ) : v.I × w.I → Space n :=
  fun ij => level M τ t • v.X ij.1 + t • w.X ij.2

def corrected (M τ t : ℝ) :=
  2 * entropy (mix v.p w.p) (centers v w M τ t) - cost n M w.energy t

private theorem offset_deriv (hM : 0 < M) (t : ℝ) :
    HasDerivAt (offset M) (2 * t^3 * M^2 / (1 + t^2 * M)^2) t := by
  have hp : 0 < 1 + t^2*M := by positivity
  have hc := ((hasDerivAt_id' t).pow 2).mul_const M
  have hd := hc.const_add 1
  convert! (hd.log hp.ne').sub (hc.div hd hp.ne') using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem cost_deriv (hM : 0 < M) (ht : 0 < t) (E : ℝ) :
    HasDerivAt (cost n M E)
      (2 * (t * (1 + t^2 * M)^2)⁻¹ * ((t^2 * M)^2 * n + t^2 * E)) t := by
  have hp : 0 < 1 + t^2*M := by positivity
  have hc := (hasDerivAt_id' t).pow 2
  have hd := (hc.mul_const M).const_add 1
  convert! ((offset_deriv hM t).const_mul (n : ℝ)).add
    ((hc.div hd hp.ne').mul_const E) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem level_deriv (hM : 0 < M) (t τ : ℝ) :
    HasDerivAt (level M τ)
      (t^3 * M^2 / (1 + t^2 * M)^2 * level M τ t) t := by
  convert! (((offset_deriv hM t).div_const 2).exp.mul_const (√τ)⁻¹) using 1
  unfold level
  ring

private theorem centers_deriv (hM : 0 < M) (ht : 0 < t) (τ : ℝ) :
    HasDerivAt (centers v w M τ)
      ((t * (1 + t^2 * M)^2)⁻¹ • (fun ij : v.I × w.I =>
        (t^2 * M)^2 • (level M τ t • v.X ij.1) +
        (1 + t^2 * M)^2 • (t • w.X ij.2))) t := by
  have hp : 0 < 1 + t^2*M := by positivity
  let X := fun ij : v.I × w.I => v.X ij.1
  let Q := fun ij : v.I × w.I => w.X ij.2
  convert! ((level_deriv hM t τ).smul_const X).add ((hasDerivAt_id' t).smul_const Q) using 1
  funext ij
  simp only [Pi.smul_apply, Pi.add_apply, X, Q, smul_add, smul_smul]
  congr 2 <;> field_simp

private theorem corrected_continuous (hM : 0 < M) (τ : ℝ) :
    Continuous (corrected v w M τ) := by
  have ho : Continuous (offset M) := continuous_iff_continuousAt.mpr fun t =>
    (offset_deriv hM t).continuousAt
  have hl : Continuous (level M τ) := continuous_iff_continuousAt.mpr fun t =>
    (level_deriv hM t τ).continuousAt
  have hu : Continuous (centers v w M τ) :=
    continuous_pi fun ij => (hl.smul continuous_const).add (continuous_id.smul continuous_const)
  have he := (differentiable_entropy (mix v.p w.p) (E := Space n)).continuous.comp hu
  have hd : Continuous (cost n M w.energy) := by
    unfold cost
    fun_prop (disch := intros; positivity)
  exact (continuous_const.mul he).sub hd

private theorem first_entropy (X : v.I → Space n) :
    entropy (mix v.p w.p) (fun ij => X ij.1) = entropy v.p X := by
  have he : pdf (mix v.p w.p) (fun ij => X ij.1) = pdf v.p X := by
    funext y
    change (∑ ij, atom (mix v.p w.p) (fun ij => X ij.1) ij y) = ∑ i, atom v.p X i y
    simp only [Fintype.sum_prod_type, GaussianBlock.atom_eq, mix, ← Finset.sum_mul,
      ← Finset.mul_sum, w.p.total, mul_one]
  simp only [entropy, Entropy.loss, he]

private theorem at_zero (M τ : ℝ) :
    corrected v w M τ 0 = 2 * entropy v.p (units (√τ) v.X) := by
  have hu : centers v w M τ 0 = fun ij => units (√τ) v.X ij.1 := by
    funext ij
    simp [centers, level, offset, units]
  rw [corrected, hu, first_entropy]
  simp [cost, offset]

private theorem derivative_bound (hM : 0 < M) (ht : 0 < t) (τ : ℝ) :
    DifferentiableAt ℝ (corrected v w M τ) t ∧ deriv (corrected v w M τ) t ≤ 0 := by
  let c := t^2 * M
  let k := (t * (1+c)^2)⁻¹
  let x := fun i => level M τ t • v.X i
  let z := fun j => t • w.X j
  let h := fun ij : v.I × w.I => c^2 • x ij.1 + (1+c)^2 • z ij.2
  let r := mix v.p w.p
  let u := centers v w M τ t
  let f := fun y => pdf r u y * ∑ ij, post r u y ij * ⟪u ij - mean r u y u, h ij⟫
  have he : HasDerivAt (fun s => entropy r (centers v w M τ s))
      (k * ∫ y, f y) t := by
    have d := (entropy_derivative r (centers_deriv v w hM ht τ) (fun _ => 0)).2
    have ds (y : Space n) :
        pdf r u y * (∑ ij, post r u y ij * ⟪u ij - mean r u y u, (k • h) ij - 0⟫)
          = k * f y := by
      simp only [f, sub_zero, Pi.smul_apply, real_inner_smul_right,
        mul_left_comm _ k, ← Finset.mul_sum]
    rw [← integral_const_mul]
    simp_rw [← ds]
    exact d
  have bound : (∫ y, f y) ≤ c^2 * n + t^2 * w.energy := by
    have a := square v.p w.p x z c
    have hz : (∑ j, w.p.prob j * ‖z j‖^2) = t^2 * w.energy := by
      simp only [z, Word.energy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        Finset.mul_sum, mul_left_comm (w.p.prob _) (t^2)]
    dsimp only at a
    rw [hz] at a
    simp only [Space, finrank_euclideanSpace_fin] at a
    exact a
  have hk : 0 ≤ k := by unfold k c; positivity
  have hd := (he.const_mul 2).sub (cost_deriv (n := n) hM ht w.energy)
  refine ⟨hd.differentiableAt, ?_⟩
  change HasDerivAt (corrected v w M τ) _ t at hd
  rw [hd.deriv]
  change 2 * (k * ∫ y, f y) - 2 * k * (c^2 * n + t^2 * w.energy) ≤ 0
  rw [← mul_assoc]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left bound (by positivity))

private theorem endpoint_id {d R ℓ : ℝ} (hd : 0 < d) (hR : 0 < R)
    (defR : d + ℓ^2 * M = R) (defτ : τ = R * exp (-(ℓ^2 * M / R))) :
    let a := ℓ / √d
    level M τ a = (√d)⁻¹ ∧ offset M a = log R - log d - ℓ^2*M / R ∧
      a^2 / (1 + a^2 * M) = ℓ^2 / R := by
  intro a
  have ht : 0 < τ := defτ.symm ▸ mul_pos hR (exp_pos _)
  have ha : a^2 = ℓ^2 / d := by rw [show a = ℓ / √d from rfl, div_pow, sq_sqrt hd.le]
  have hr : 1 + a^2 * M = R / d := by rw [ha, ← defR]; field_simp
  have hv : a^2 / (1 + a^2 * M) = ℓ^2 / R := by rw [hr, ha]; field_simp
  have hoff : offset M a = log R - log d - ℓ^2*M / R := by
    unfold offset
    rw [hr, log_div hR.ne' hd.ne', ha]
    field_simp
  refine ⟨?_, hoff, hv⟩
  apply (sq_eq_sq₀ (show 0 ≤ level M τ a by unfold level; positivity)
    (by positivity)).mp
  have hex : exp (offset M a / 2)^2 = τ / d := by
    rw [← exp_nat_mul]
    push_cast
    rw [show 2 * (offset M a / 2) = log R - log d + -(ℓ^2*M/R) by rw [hoff]; ring,
      exp_add, exp_sub, exp_log hR, exp_log hd, defτ]
    ring
  rw [level, mul_pow, hex, inv_pow, inv_pow, sq_sqrt ht.le, sq_sqrt hd.le]
  field_simp

private theorem endpoint {d R ℓ : ℝ} (hd : 0 < d) (hR : 0 < R)
    (defR : d + ℓ^2 * M = R) (defτ : τ = R * exp (-(ℓ^2 * M / R)))
    (path : corrected v w M τ (ℓ / √d) ≤ corrected v w M τ 0) :
    (v.join w ℓ).H d ≤ n * log R + ℓ^2 / R * (w.energy - n*M) +
      v.H τ - n * log τ := by
  have ht : 0 < τ := defτ.symm ▸ mul_pos hR (exp_pos _)
  obtain ⟨hl, ho, hc⟩ := endpoint_id hd hR defR defτ
  have hu : centers v w M τ (ℓ / √d) = units (√d) (v.join w ℓ).X := by
    funext ij
    rw [centers, hl]
    simp only [units, Word.join, smul_add, smul_smul, div_eq_mul_inv,
      mul_comm ℓ]
  rw [at_zero, corrected, hu, cost, ho, hc] at path
  rw [Word.H_eq _ hd, Word.H_eq _ ht]
  change 2 * entropy (mix v.p w.p) (units (√d) (v.join w ℓ).X) + _ - _ ≤ _
  apply sub_nonpos.mp
  apply le_trans _ (sub_nonpos.mpr path)
  exact le_of_eq (by ring!)

private theorem corrected_antitone (hM : 0 < M) (τ : ℝ) :
    AntitoneOn (corrected v w M τ) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (corrected_continuous v w hM τ).continuousOn
  · rw [interior_Ici]
    exact fun t ht => (derivative_bound v w hM ht τ).1.differentiableWithinAt
  · rw [interior_Ici]
    exact fun t ht => (derivative_bound v w hM ht τ).2


/-- Comparison with an arbitrary reference M for the second input.
The energy correction uses the actual energy of that input. -/
theorem one_block {d R ℓ : ℝ} (hd : 0 < d) (hM : 0 < M) (hl : 0 ≤ ℓ)
    (defR : d + ℓ^2 * M = R) (defτ : τ = R * exp (-(ℓ^2 * M / R))) :
    (v.join w ℓ).H d ≤ n * log R + ℓ^2 / R * (w.energy - n*M) +
      v.H τ - n * log τ := by
  have hR : 0 < R := by rw [← defR]; positivity
  have h : 0 ≤ ℓ / √d := by positivity
  apply endpoint v w hd hR defR defτ
  exact corrected_antitone v w hM τ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

/-- The ideal Gaussian comparison with no spectral restriction. -/
theorem weak {d q : ℝ} (hd : 0 < d) (hq : 0 < q) :
    let τ := (q+d) * exp (-q / (q+d))
    (v.join w (√q)).H d - n * log (q+d) - q / (q+d) * (w.energy - n)
      ≤ v.H τ - n * log τ := by
  intro τ
  have h := one_block v w (M := 1) (R := q+d) (τ := τ) hd one_pos (sqrt_nonneg q)
    (by rw [sq_sqrt hq.le]; ring)
    (by rw [sq_sqrt hq.le, mul_one, ← neg_div])
  rw [sq_sqrt hq.le, mul_one] at h
  linarith only [h]

/-- At the end of the short path the reference is Bℓ and the
interferer's amplitude is ℓ. -/
theorem euler {ℓ B M : ℝ} (hB : 0 < B) (hM : 0 < M) (hl : 0 < ℓ)
    (hd : 0 < B*ℓ-M*ℓ^2) :
    let τ := B*ℓ*exp (-ℓ*M/B)
    (v.join w ℓ).H (B*ℓ-M*ℓ^2) ≤ n*log (B*ℓ) + ℓ*(w.energy-n*M)/B +
      v.H τ - n*log τ := by
  intro τ
  have h := one_block v w (R := B*ℓ) (τ := τ) hd hM hl.le (by ring) (by
    unfold τ
    congr 2
    field_simp)
  rw [show ℓ^2 / (B*ℓ) * (w.energy-n*M) = ℓ*(w.energy-n*M)/B by field_simp] at h
  exact h

end Six.WeakSync
