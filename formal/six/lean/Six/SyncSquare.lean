import Six.Basic
import Six.WeakSquare
import Letters.GaussianBlock

/-! The synchronized square for finite inputs. Each coordinate has its
own rate. Only the coefficient of the posterior cross term is shared. -/

noncomputable section
namespace Six.Sync

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
open Letters.ShiftLaw MeasureTheory Finset
open scoped RealInnerProductSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}

def energy (p : Law ι) (x : ι → Space n) (k : Fin n) : ℝ :=
  ∑ i, p.prob i * (x i k)^2

def sumCenters (x : ι → Space n) (z : κ → Space n) (ij : ι × κ) :=
  x ij.1 + z ij.2

def residual (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
    (h s : Fin n → ℝ) (y : Space n) (k : Fin n) : ℝ :=
  let u := sumCenters x z
  let M := mean (mix p q) u y (fun ij => x ij.1)
  let J := mean (mix p q) u y (fun ij => z ij.2)
  y k - ((1+h k)*M k + (1+s k)*J k)

def swapGap (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
    (y : Space n) : ℝ :=
  let u := sumCenters x z
  let M := mean (mix p q) u y (fun ij => x ij.1)
  let J := mean (mix p q) u y (fun ij => z ij.2)
  ⟪M,J⟫ - ∑ ij, post (mix p q) u y ij * ⟪x ij.1, z ij.2⟫

def loss (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
    (h s r : Fin n → ℝ) (C : ℝ) : ℝ :=
  ∫ y, pdf (mix p q) (sumCenters x z) y *
    ((∑ k, r k * (residual p q x z h s y k)^2) + C * swapGap p q x z y)

def perturb (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
    (D : Fin n → ℝ) : ℝ :=
  let u := sumCenters x z
  ∫ y, pdf (mix p q) u y *
    ∑ ij, post (mix p q) u y ij *
      ⟪u ij - mean (mix p q) u y u, WithLp.toLp 2 (fun k => D k * x ij.1 k)⟫

theorem swapGap_nonneg (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
    (y : Space n) : 0 ≤ swapGap p q x z y :=
  sub_nonneg.mpr (WeakSync.swap p q x z y)

theorem loss_nonneg (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
    (h s r : Fin n → ℝ) (C : ℝ) (hr : ∀ k, 0 ≤ r k) (hC : 0 ≤ C) :
    0 ≤ loss p q x z h s r C :=
  integral_nonneg fun y => mul_nonneg (pdf_pos _ _ _).le
    (add_nonneg (sum_nonneg fun k _ => mul_nonneg (hr k) (sq_nonneg _))
      (mul_nonneg hC (swapGap_nonneg p q x z y)))

section Atoms

open ProbabilityTheory

private theorem noise_square (v : Space n) (hv : ‖v‖ = 1) (a : ℝ) :
    (∫ y, (⟪v,y⟫ - a)^2 ∂stdGaussian (Space n)) = 1 + a^2 := by
  have he : (∫ y, ⟪v,y⟫^2 ∂stdGaussian (Space n)) = 1 := by
    have hu := congrArg (fun F : Space n →L[ℝ] Space n →L[ℝ] ℝ => F v v)
      (covarianceBilin_stdGaussian (E := Space n))
    change covarianceBilin (stdGaussian (Space n)) v v = innerSL ℝ v v at hu
    rw [covarianceBilin_apply IsGaussian.memLp_two_id, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, hv, one_pow] at hu
    simpa only [id_eq, integral_id_stdGaussian, sub_zero, sq] using hu
  have hi : Integrable (fun y : Space n => y) (stdGaussian (Space n)) := IsGaussian.integrable_id
  have hm := (hi.const_inner (𝕜 := ℝ) v).mul_const (2*a)
  have hs : Integrable (fun y => ⟪v,y⟫^2) (stdGaussian (Space n)) := Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero)
  have h (y : Space n) : (⟪v,y⟫-a)^2 = ⟪v,y⟫^2 - ⟪v,y⟫*(2*a) + a^2 := by ring
  simp_rw [h]
  have hi₂ : Integrable (fun y => ⟪v,y⟫^2 - ⟪v,y⟫*(2*a)) (stdGaussian (Space n)) := hs.sub hm
  rw [integral_add hi₂ (integrable_const _), integral_sub hs hm,
    integral_mul_const, integral_inner hi, integral_id_stdGaussian, inner_zero_right,
    zero_mul, sub_zero, he, integral_const, probReal_univ, one_smul]

private theorem atom_coord (p : Law ι) (u : ι → Space n) (i : ι) (k : Fin n) (a : ℝ) :
    Integrable (fun y => atom p u i y * ((y-u i) k - a)^2) ∧
      (∫ y, atom p u i y * ((y-u i) k - a)^2) = p.prob i * (1+a^2) := by
  have he : (∫ y, atom p u i y * ((y-u i) k - a)^2) = p.prob i * (1+a^2) := by
    simp_rw [GaussianBlock.atom_eq, mul_assoc]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun y : Space n => GaussianList.pdf 1 y * (y k - a)^2) (u i),
      ← GaussianList.integral_gaussian one_pos (fun y : Space n => (y k - a)^2),
      GaussianList.gaussian_one]
    have hn : ‖(EuclideanSpace.single k 1 : Space n)‖ = 1 := by simp
    rw [← noise_square _ hn a]
    simp [EuclideanSpace.inner_single_left]
  refine ⟨?_, he⟩
  rcases (p.nonneg i).eq_or_lt with hz | hp
  · simp [GaussianBlock.atom_eq, ← hz]
  exact Integrable.of_integral_ne_zero (he.trans_ne (by positivity))

end Atoms

private def atomCost (p : Law ι) (u : ι → Space n) (b : ι → ℝ) (k : Fin n) (y : Space n) :=
  ∑ i, atom p u i y * ((y-u i) k - b i)^2

private theorem atomCost_int (p : Law ι) (u : ι → Space n) (b : ι → ℝ) (k : Fin n) :
    Integrable (atomCost p u b k) ∧
      (∫ y, atomCost p u b k y) = 1 + ∑ i, p.prob i * (b i)^2 := by
  refine ⟨integrable_finsetSum _ fun i _ => (atom_coord p u i k (b i)).1, ?_⟩
  unfold atomCost
  rw [integral_finsetSum _ fun i _ => (atom_coord p u i k (b i)).1]
  simp only [fun i => (atom_coord p u i k (b i)).2, mul_add, mul_one, sum_add_distrib, p.total]

private theorem energy_mix (p : Law ι) (q : Law κ) (x : ι → ℝ) (z : κ → ℝ) (h s : ℝ)
    (hx : ∑ i, p.prob i * x i = 0) :
    (∑ ij, (mix p q).prob ij * (h*x ij.1 + s*z ij.2)^2) =
      h^2 * (∑ i, p.prob i * (x i)^2) + s^2 * (∑ j, q.prob j * (z j)^2) := by
  have he (i : ι) (j : κ) :
      p.prob i * q.prob j * (h*x i + s*z j)^2 =
      h^2 * (p.prob i * x i^2) * q.prob j + p.prob i * (s^2 * (q.prob j * z j^2))
       + (p.prob i * x i) * (2*h*s*q.prob j*z j) := by ring
  rw [Fintype.sum_prod_type]
  simp only [mix, he, sum_add_distrib, ← mul_sum, q.total, mul_one, ← sum_mul,
    p.total, one_mul, hx, zero_mul, add_zero]



private theorem coordinate_balance (w : ι → ℝ) (hw : ∑ i, w i = 1)
    (x z v : ι → ℝ) (y h s r C D : ℝ)
    (hv : ∀ i, v i = -((r*(1+h)^2+D)*x i+r*(1+s)^2*z i)/2)
    (hm : r*(s-h)^2 = C) :
    let M := ∑ i, w i * x i
    let J := ∑ i, w i * z i
    r * (y - ((1+h)*M + (1+s)*J))^2 + C * (M*J - ∑ i, w i * (x i*z i)) =
      r * (∑ i, w i * (y-(x i+z i)-(h*x i+s*z i))^2) +
      2 * (∑ i, w i * ((x i+z i-(M+J))*v i)) +
      ∑ i, w i * ((x i+z i-(M+J))*(D*x i)) := by
  intro M J
  have ha := WeakSync.square_average w hw x z y (1+h) (1+s)
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, Real.inner_apply,
    show 1+s-(1+h) = s-h by ring] at ha
  have he : r * (y - ((1+h)*M + (1+s)*J))^2 + C * (M*J - ∑ i, w i * (x i*z i)) =
      r * ((∑ i, w i * (y - ((1+h)*x i + (1+s)*z i))^2) -
        ∑ i, w i * ((x i+z i-(M+J))*((1+h)^2*x i + (1+s)^2*z i))) := by
    rw [← hm]
    unfold M J
    linear_combination -r * ha
  rw [he, ← sum_sub_distrib, mul_sum, mul_sum, mul_sum]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [hv]; ring

private theorem mean_coord (p : Law ι) (u x : ι → Space n) (y : Space n) (k : Fin n) :
    mean p u y x k = ∑ i, post p u y i * x i k := by
  change EuclideanSpace.proj k (∑ i, post p u y i • x i) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => rfl

private theorem inner_coord (v w : Space n) : ⟪v,w⟫ = ∑ k, v k * w k := by
  simp only [PiLp.inner_apply, Real.inner_apply]


private theorem pair_coord (p : Law ι) (u x z : ι → Space n) (y : Space n) :
    (∑ i, post p u y i * ⟪x i, z i⟫) =
      ∑ k, ∑ i, post p u y i * (x i k * z i k) := by
  simp only [inner_coord, mul_sum]
  exact sum_comm

private def weightedVelocity (p : Law ι) (u v : ι → Space n) (y : Space n) :=
  pdf p u y * ∑ i, post p u y i * ⟪u i - mean p u y u, v i⟫

private def extra (x : ι → Space n) (D : Fin n → ℝ) (ij : ι × κ) : Space n :=
  WithLp.toLp 2 (fun k => D k * x ij.1 k)

private def offset (x : ι → Space n) (z : κ → Space n) (h s : Fin n → ℝ)
    (k : Fin n) (ij : ι × κ) := h k * x ij.1 k + s k * z ij.2 k

private theorem pointwise {x : ι → Space n} {z : κ → Space n}
    {h s r D : Fin n → ℝ} {C : ℝ} {v : ι × κ → Space n}
    (p : Law ι) (q : Law κ)
    (hv : ∀ i j k, v (i,j) k = -((r k*(1+h k)^2+D k)*x i k+r k*(1+s k)^2*z j k)/2)
    (hm : ∀ k, r k*(s k-h k)^2=C) (y : Space n) :
    let m := mix p q
    let u := sumCenters x z
    pdf m u y * ((∑ k, r k * (residual p q x z h s y k)^2) + C * swapGap p q x z y) =
      (∑ k, r k * atomCost m u (offset x z h s k) k y) +
      2 * weightedVelocity m u v y + weightedVelocity m u (extra x D) y := by
  intro m u
  let X := fun ij : ι × κ => x ij.1
  let Z := fun ij : ι × κ => z ij.2
  let M := mean m u y X
  let J := mean m u y Z
  let V := fun i => u i - mean m u y u
  have he : mean m u y u = M + J := by
    simp only [M, J, mean, u, sumCenters, smul_add, sum_add_distrib, X, Z]
  have hvk (i : ι × κ) (k : Fin n) : V i k = X i k + Z i k - (M k+J k) := by
    unfold V
    rw [he]
    rfl
  have hcost (k : Fin n) : atomCost m u (offset x z h s k) k y =
      pdf m u y * ∑ i, post m u y i *
        (y k - (X i k + Z i k) - (h k * X i k + s k * Z i k))^2 := by
    simp only [mul_sum, ← mul_assoc, pdf_post]
    rfl
  have hb (k : Fin n) :
      r k * (residual p q x z h s y k)^2 +
        C * (M k * J k - ∑ i, post m u y i * (X i k * Z i k)) =
      r k * (∑ i, post m u y i * (y k - (X i k + Z i k) - (h k * X i k + s k * Z i k))^2) +
      2 * (∑ i, post m u y i * (V i k * v i k)) +
      ∑ i, post m u y i * (V i k * extra x D i k) := by
    change r k * (y k - ((1+h k)*M k + (1+s k)*J k))^2 + _ = _
    simp only [hvk, M, J, mean_coord]
    exact coordinate_balance (post m u y) (post_sum m u y) (fun i => X i k) (fun i => Z i k)
      (fun i => v i k) (y k) (h k) (s k) (r k) C (D k) (fun i => hv i.1 i.2 k) (hm k)
  have ht := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun k _ => hb k)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at ht
  change pdf m u y * ((∑ k, r k * (residual p q x z h s y k)^2) +
      C * (⟪M,J⟫ - ∑ i, post m u y i * ⟪X i,Z i⟫)) =
    (∑ k, r k * atomCost m u (offset x z h s k) k y) +
      2 * (pdf m u y * ∑ i, post m u y i * ⟪V i, v i⟫) +
      pdf m u y * ∑ i, post m u y i * ⟪V i, extra x D i⟫
  rw [inner_coord, pair_coord, pair_coord, pair_coord, ht]
  simp only [hcost, mul_add, mul_sum, mul_left_comm _ (pdf m u y)]


/-- The nonnegative integrand in the square identity is integrable. The
identity itself supplies the estimate, without a lower bound on any atom. -/
theorem integrable_loss (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
    (h s r : Fin n → ℝ) (C : ℝ) (hm : ∀ k, r k*(s k-h k)^2=C) :
    Integrable (fun y => pdf (mix p q) (sumCenters x z) y *
      ((∑ k, r k * (residual p q x z h s y k)^2) + C * swapGap p q x z y)) := by
  let m := mix p q
  let u := sumCenters x z
  let D := fun _ : Fin n => (0 : ℝ)
  let v : ι × κ → Space n := fun i => WithLp.toLp 2 fun k =>
    -((r k*(1+h k)^2+D k)*x i.1 k+r k*(1+s k)^2*z i.2 k)/2
  have hv : ∀ i j k, v (i,j) k = -((r k*(1+h k)^2+D k)*x i k+r k*(1+s k)^2*z j k)/2 :=
    fun _ _ _ => rfl
  simp_rw [pointwise p q hv hm]
  exact ((integrable_finsetSum _ fun k _ =>
    (atomCost_int m u (offset x z h s k) k).1.const_mul (r k)).add
    ((WeakSync.integrable_velocity m u v).const_mul 2)).add
    (WeakSync.integrable_velocity m u (extra x D))

private theorem balance {p : Law ι} {q : Law κ} {x : ι → Space n} {z : κ → Space n}
    {h s r D : Fin n → ℝ} {C : ℝ} {v : ι × κ → Space n}
    (hv : ∀ i j k, v (i,j) k = -((r k*(1+h k)^2+D k)*x i k+r k*(1+s k)^2*z j k)/2)
    (hm : ∀ k, r k*(s k-h k)^2=C) (hx : ∀ k, ∑ i,p.prob i * x i k = 0) :
    loss p q x z h s r C =
      (∑ k, r k * (1+(h k)^2 * energy p x k+(s k)^2 * energy q z k)) +
      2 * (∫ y, weightedVelocity (mix p q) (sumCenters x z) v y) + perturb p q x z D := by
  let m := mix p q
  let u := sumCenters x z
  let F := fun k y => r k * atomCost m u (offset x z h s k) k y
  have hf (k : Fin n) : Integrable (F k) :=
    (atomCost_int m u (offset x z h s k) k).1.const_mul _
  have hf' (k : Fin n) : (∫ y, F k y) =
      r k * (1+(h k)^2 * energy p x k+(s k)^2 * energy q z k) := by
    unfold F
    rw [integral_const_mul, (atomCost_int m u (offset x z h s k) k).2, add_assoc]
    exact congrArg (fun a => r k * (1+a))
      (energy_mix p q (fun i => x i k) (fun j => z j k) (h k) (s k) (hx k))
  have hg : Integrable (fun y => 2 * weightedVelocity m u v y) :=
    (WeakSync.integrable_velocity m u v).const_mul _
  have he : Integrable (weightedVelocity m u (extra x D)) :=
    WeakSync.integrable_velocity m u (extra x D)
  have ht : Integrable (fun y => ∑ k, F k y) := integrable_finsetSum _ fun k _ => hf k
  unfold loss
  simp_rw [pointwise p q hv hm]
  change (∫ y, (∑ k, F k y) + 2 * weightedVelocity m u v y + weightedVelocity m u (extra x D) y) = _
  rw [integral_add (ht.fun_add hg) he, integral_add ht hg,
    integral_const_mul, integral_finsetSum _ (fun k _ => hf k)]
  simp_rw [hf']
  rfl

/-- Twice the output entropy along a synchronized finite Gaussian path.
The perturbation acts only on the first input. The first input is centered
in each coordinate, so averaging over product weights removes the mixed
energy term. No centering hypothesis on the second input is needed. -/
theorem entropy_step {p : Law ι} {q : Law κ} {x : ι → Space n} {z : κ → Space n}
    {h s r D : Fin n → ℝ} {C w : ℝ} {u : ℝ → ι × κ → Space n} {u' : ι × κ → Space n}
    (hu : HasDerivAt u u' w) (hc : ∀ i j, u w (i,j) = x i + z j)
    (hv : ∀ i j k, u' (i,j) k = -((r k*(1+h k)^2+D k)*x i k+r k*(1+s k)^2*z j k)/2)
    (hm : ∀ k, r k*(s k-h k)^2=C) (hx : ∀ k, ∑ i,p.prob i * x i k = 0) :
    HasDerivAt (fun t => 2 * entropy (mix p q) (u t))
      ((loss p q x z h s r C - perturb p q x z D) -
       ∑ k, r k * (1+(h k)^2 * energy p x k+(s k)^2 * energy q z k)) w := by
  have he : u w = sumCenters x z := funext fun i => hc i.1 i.2
  have hd := (entropy_derivative (mix p q) hu (fun _ => 0)).2
  simp only [sub_zero, he] at hd
  rw [balance hv hm hx, add_sub_cancel_right, add_sub_cancel_left]
  exact hd.const_mul 2

end Six.Sync
