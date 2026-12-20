import Six.SyncJoinInteraction

/-! Resolve the joint entropy variation into mean posterior
covariances of individual coordinates. All expectations are taken
under the true output density. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative Letters.ShiftLaw MMSE Real Finset
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {n : ℕ} (p : Law ι) (u : ι → Space n)
  (f g h : ι → ℝ)

def momentCov := ∫ y, Entropy.pdf p u y * MMSE.cov p u f g y

theorem moment_int : Integrable (fun y => Entropy.pdf p u y * MMSE.cov p u f g y) := by
  refine ((integrable_pdf p u).mul_const (2*‖f‖*‖g‖)).mono'
    ((integrable_pdf p u).aestronglyMeasurable.mul
      (continuous_cov p u f g).aestronglyMeasurable) ?_
  refine ae_of_all _ fun y => ?_
  rw [norm_mul,Real.norm_of_nonneg (pdf_pos _ _ _).le]
  exact mul_le_mul_of_nonneg_left (cov_bound _ _ _ _ _) (pdf_pos _ _ _).le

theorem moment_symm : momentCov p u f g = momentCov p u g f := by
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [cov_centered,cov_centered]
  exact congrArg (Entropy.pdf p u y * ·) (sum_congr rfl fun i _ => by ring)

theorem moment_add :
    momentCov p u f (fun a => g a + h a) = momentCov p u f g + momentCov p u f h := by
  unfold momentCov
  rw [← integral_add (moment_int p u f g) (moment_int p u f h)]
  simp only [MMSE.cov,mul_add,sum_add_distrib]

theorem moment_sum :
    momentCov p u (fun a => f a + g a) h = momentCov p u f h + momentCov p u g h := by
  rw [moment_symm, moment_add, moment_symm p u h f, moment_symm p u h g]

theorem moment_smul (t : ℝ) :
    momentCov p u f (fun a => t*g a) = t * momentCov p u f g := by
  unfold momentCov
  simp only [MMSE.cov,mul_left_comm _ t, ← mul_sum, integral_const_mul]

theorem coord_estimate (x : ι → Space n) (y : Space n) (i : Fin n) :
    mean p u y x i = estimate p u (fun a => x a i) y := by
  change EuclideanSpace.proj i (∑ a, post p u y a • x a) = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => rfl

theorem point_dot (x z : Space n) : ⟪x,z⟫ = ∑ i, x i * z i := by
  simp only [PiLp.inner_apply,Real.inner_apply]

theorem velocity_cov (v : ι → Space n) :
    (∫ y, Entropy.pdf p u y * ∑ a, post p u y a * ⟪u a - mean p u y u,v a⟫) =
      ∑ i, momentCov p u (fun a => u a i) (fun a => v a i) := by
  unfold momentCov
  rw [← integral_finsetSum _ (fun i _ => moment_int p u (fun a => u a i) (fun a => v a i))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← mul_sum]
  refine congrArg (Entropy.pdf p u y * ·) ?_
  simp only [point_dot,mul_sum,PiLp.sub_apply,coord_estimate,MMSE.cov,mul_assoc]
  exact sum_comm

def mixed (x z : ι → Space n) (i : Fin n) :=
  momentCov p u (fun a => x a i) (fun a => z a i)

theorem mixed_diag (x z : ι → Space n) (y : Space n) (i : Fin n) :
    MMSE.cov p u (fun a => x a i) (fun a => z a i) y =
      (∑ a, post p u y a * (x a i * z a i)) - mean p u y x i * mean p u y z i := by
  rw [coord_estimate,coord_estimate]
  simp only [MMSE.cov,mul_sub,sub_mul,sum_sub_distrib,mul_assoc,
    mul_left_comm (post p u y _) (estimate _ _ _ _), ← mul_sum]
  rfl

theorem mixed_dot (x z : ι → Space n) :
    (∫ y, Entropy.pdf p u y * (⟪mean p u y x, mean p u y z⟫ -
      ∑ a, post p u y a * ⟪x a,z a⟫)) = -∑ i, mixed p u x z i := by
  unfold mixed momentCov
  rw [← integral_finsetSum _ (fun i _ => moment_int p u (fun a => x a i) (fun a => z a i)),
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← mul_sum,← mul_neg]
  refine congrArg (Entropy.pdf p u y * ·) ?_
  simp only [mixed_diag,point_dot,sum_sub_distrib,mul_sum,neg_sub]
  rw [sum_comm (s := univ) (t := univ) (f := fun a i =>
    post p u y a * (x a i * z a i))]

end Six.SyncJoin

namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative Letters.ShiftLaw MMSE Real Finset Sync

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)

def mixedGap (i : Fin n) :=
  -mixed (mix p q) (sumCenters x z) (fun ab => x ab.1) (fun ab => z ab.2) i

def mixedFirst (i : Fin n) :=
  mixed (mix p q) (sumCenters x z) (fun ab => x ab.1) (fun ab => x ab.1) i

def mixedSecond (i : Fin n) :=
  mixed (mix p q) (sumCenters x z) (fun ab => z ab.2) (fun ab => z ab.2) i

theorem gamma_sum :
    ∑ i, mixedGap p q x z i = gamma p q x z := by
  rw [show (∑ i, mixedGap p q x z i) =
    -∑ i, mixed (mix p q) (sumCenters x z) (fun ab => x ab.1) (fun ab => z ab.2) i
    from sum_neg_distrib _]
  exact (mixed_dot (mix p q) (sumCenters x z) (fun ab => x ab.1) (fun ab => z ab.2)).symm

theorem perturb_sum (d : Fin n → ℝ) :
    perturb p q x z d =
      ∑ i, d i * (mixedFirst p q x z i - mixedGap p q x z i) := by
  let v : ι × κ → Space n := fun ab => WithLp.toLp 2 fun i => d i*x ab.1 i
  refine (velocity_cov (mix p q) (sumCenters x z) v).trans ?_
  refine sum_congr rfl fun i _ => ?_
  let f := fun ab : ι × κ => x ab.1 i
  let g := fun ab : ι × κ => z ab.2 i
  let u := sumCenters x z
  let r := mix p q
  change momentCov r u (fun ab => f ab + g ab) (fun ab => d i * f ab) =
    d i * (momentCov r u f f - -momentCov r u f g)
  rw [moment_smul, moment_sum, moment_symm r u g f,sub_neg_eq_add]

theorem variation_row (v : ι × κ → Space n) (i : Fin n) (a b : ℝ)
    (hv : ∀ t, v t i = -(a * x t.1 i + b * z t.2 i) / 2) :
    2 * momentCov (mix p q) (sumCenters x z) (fun t => sumCenters x z t i) (fun t => v t i) =
      -(a*(mixedFirst p q x z i - mixedGap p q x z i) +
        b*(mixedSecond p q x z i - mixedGap p q x z i)) := by
  let f := fun ab : ι × κ => x ab.1 i
  let g := fun ab : ι × κ => z ab.2 i
  let u := sumCenters x z
  let r := mix p q
  have he : (fun t => v t i) = fun t => (-a/2)*f t + (-b/2)*g t := by
    funext t
    rw [hv]
    unfold f g
    ring
  rw [he]
  change 2 * momentCov r u (fun t => f t + g t) (fun t => (-a/2)*f t + (-b/2)*g t) =
    -(a*(momentCov r u f f - -momentCov r u f g) + b*(momentCov r u g g - -momentCov r u f g))
  rw [moment_add,moment_smul,moment_smul,moment_sum,moment_sum,moment_symm r u g f]
  ring

variable {A B w : ℝ} (C : Fin n → Clock A B) (X Z : Word n)

def separateRisk (T : Fin n → ℝ) (i : Fin n) :=
  MMSE.M (axes n) X.p X.X T i / T i

def firstExcess (w : ℝ) (i : Fin n) :=
  mixedFirst X.p Z.p (direct C X w) (opposite C Z w) i -
    separateRisk X (fun j => (C j).k w) i

def secondExcess (w : ℝ) (i : Fin n) :=
  mixedSecond X.p Z.p (direct C X w) (opposite C Z w) i -
    separateRisk Z (fun j => (C j).s w) i

/-- The synchronized interaction identity with both posterior
variance increments measured directly under their output laws. -/
theorem interaction_identity (hw : w ∈ Set.Ioo A B) :
    interactionRate X Z C w =
      ∑ i, ((SyncJoin.speed (C i) w + (C i).rate w*(1+(C i).s w)^2) *
        mixedGap X.p Z.p (direct C X w) (opposite C Z w) i -
        SyncJoin.speed (C i) w * firstExcess C X Z w i -
        (C i).rate w*(1+(C i).s w)^2 * secondExcess C X Z w i) := by
  have hd := (entropy_derivative (mix X.p Z.p) (reading_deriv C X Z hw) (fun _ => 0)).2
  simp only [sub_zero] at hd
  have he := (reading_entropy_deriv C X Z hw).unique (hd.const_mul 2)
  rw [velocity_cov, mul_sum] at he
  rw [interactionRate,he,weightedRisk,weightedRisk,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi := variation_row X.p Z.p (direct C X w) (opposite C Z w) (velocity C X Z w) i
    (SyncJoin.speed (C i) w) ((C i).rate w*(1+(C i).s w)^2) (fun _ => rfl)
  unfold firstExcess secondExcess separateRisk
  unfold reading
  rw [hi]
  ring

end Six.SyncJoin
