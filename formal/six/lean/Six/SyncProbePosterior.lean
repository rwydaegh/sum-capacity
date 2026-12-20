import Six.SyncJoinPair
import Six.SyncPosterior
import Six.MMSE

/-! Finite posterior integrals for a Gaussian observation. The index
law may have zero probabilities. -/

noncomputable section
namespace Six.SyncProbe

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
  MeasureTheory ProbabilityTheory Label Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n m : ℕ}

variable (p : Law ι) (x : ι → Space n) (y : ι → Space m)

def posterior (z : Space n) : Law ι := ⟨post p x z,post_nonneg p x z,post_sum p x z⟩

theorem post_meas : Measurable (fun z => (posterior p x z).prob) := by
  have ha (i : ι) : Continuous (atom p x i) := by unfold atom Score.component; fun_prop
  have hd : Continuous (pdf p x) := continuous_finsetSum _ fun i _ => ha i
  exact (continuous_pi fun i => (ha i).div hd fun z => (pdf_pos _ _ _).ne').measurable

theorem post_int {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (FiniteLabels.laws ι)) :
    Integrable (fun z => f (posterior p x z).prob) (output p x) := by
  let : IsProbabilityMeasure (output p x) := output_probability p x
  exact integrable_posterior (output p x) (posterior p x) (post_meas p x) hf

theorem post_bary (i : ι) : (∫ z, (posterior p x z).prob i ∂output p x) = p.prob i := by
  rw [integral_output]
  simp only [posterior,pdf_post,integral_atom]

def avg (p : Law ι) (f : ι → ℝ) := ∑ i, p.prob i * f i

def energy (p : Law ι) (x : ι → Space n) := avg p (fun i => ‖x i‖^2)

theorem energy_nonneg : 0 ≤ energy p x :=
  sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (sq_nonneg _)

theorem avg_int (f : ι → ℝ) :
    Integrable (fun z => avg (posterior p x z) f) (output p x) := by
  exact post_int p x (f := fun b => ∑ i, b i * f i) (by fun_prop)

theorem avg_bary (f : ι → ℝ) :
    (∫ z, avg (posterior p x z) f ∂output p x) = avg p f := by
  have hi (i : ι) : Integrable (fun z => (posterior p x z).prob i * f i) (output p x) :=
    (post_int p x (continuous_apply i).continuousOn).mul_const _
  unfold avg
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_mul_const,post_bary]

def given := ∫ z, gaussian y (posterior p x z).prob ∂output p x

theorem given_int :
    Integrable (fun z => gaussian y (posterior p x z).prob) (output p x) :=
  post_int p x (FiniteLabels.continuousOn_entropy y)

def floorH (n : ℕ) := (n : ℝ)*(1+log (2*π))/2

theorem zero_eq : gaussian (fun _ => (0 : Space n)) p.prob = floorH n := by
  rw [gaussian_zero]
  simp only [Space,finrank_euclideanSpace_fin,floorH]

theorem upper (a : Space n) :
    gaussian x p.prob ≤ floorH n + avg p (fun i => ‖x i-a‖^2)/2 := by
  simpa only [Space,finrank_euclideanSpace_fin,floorH,avg] using gaussian_upper p x a

theorem disc_eq :
    disc p.prob - (∫ z, disc (posterior p x z).prob ∂output p x) =
      gaussian x p.prob - floorH n := by
  rw [integral_output,← zero_eq p]
  exact posterior_disc p x


open SyncJoin WithLp

theorem pack_volume (n m : ℕ) :
    MeasurePreserving (pack n m) (volume.prod volume) volume := by
  let W := WithLp 2 (Space n × Space m)
  let e : W ≃ₗᵢ[ℝ] Space (n+m) :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ _).trans (unstack n m).symm.toLinearEquiv
      norm_map' := by
        intro z
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [prod_norm_sq_eq_of_L2]
        exact stack_sq z.ofLp.1 z.ofLp.2 }
  exact e.measurePreserving.comp (volume_preserving_toLp _ _)

theorem stack_noise (u y : Space n) (v z : Space m) :
    GaussianList.pdf 1 (stack y z - stack u v) =
      GaussianList.pdf 1 (y-u) * GaussianList.pdf 1 (z-v) := by
  have hn : ‖stack y z - stack u v‖^2 = ‖y-u‖^2 + ‖z-v‖^2 := by
    have hex : stack y z - stack u v = stack (y-u) (z-v) :=
      (map_sub (unstack n m).symm (y,z) (u,v)).symm
    rw [hex,stack_sq]
  have hd : Module.finrank ℝ (Space (n+m)) =
      Module.finrank ℝ (Space n) + Module.finrank ℝ (Space m) := by
    simp only [Space,finrank_euclideanSpace_fin]
  rw [GaussianList.pdf, GaussianList.pdf, GaussianList.pdf, hn, GaussianList.mass,
    GaussianList.mass, GaussianList.mass, hd, Nat.cast_add, add_div,
    rpow_add (by positivity : 0 < 2 * Real.pi * 1), neg_add, add_div, exp_add, div_mul_div_comm]

theorem density (u : Space n) (v : Space m) :
    pdf p (fun i => stack (x i) (y i)) (stack u v) =
      pdf p x u * pdf (posterior p x u) y v := by
  change (∑ i, atom p (fun j => stack (x j) (y j)) i (stack u v)) = pdf p x u * ∑ i, atom (posterior p x u) y i v
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [GaussianBlock.atom_eq,stack_noise,← mul_assoc,posterior,pdf_post]

def joint (z : Space n × Space m) :=
  pdf p (fun i => stack (x i) (y i)) (stack z.1 z.2) *
  loss p (fun i => stack (x i) (y i)) (stack z.1 z.2)

theorem joint_int :
    Integrable (joint p x y) (volume.prod volume) :=
  (pack_volume n m).integrable_comp_of_integrable (integrable_pdf_loss p
    (fun i => stack (x i) (y i)) (fun i => stack (x i) (y i)))

theorem joint_flip (u : Space n) (v : Space m) :
    joint p x y (u,v) = joint p y x (v,u) := by
  have he : pdf p (fun i => stack (x i) (y i)) (stack u v) =
      pdf p (fun i => stack (y i) (x i)) (stack v u) := by
    change (∑ i, atom p (fun j => stack (x j) (y j)) i (stack u v)) = ∑ i, atom p (fun j => stack (y j) (x j)) i (stack v u)
    exact sum_congr rfl fun i _ => by
      rw [GaussianBlock.atom_eq,GaussianBlock.atom_eq,stack_noise,stack_noise,mul_comm
        (GaussianList.pdf 1 (u-x i))]
  simp only [joint,loss,he]

theorem row (u : Space n) :
    (∫ v, joint p x y (u,v)) = pdf p x u * loss p x u +
      pdf p x u * gaussian y (posterior p x u).prob := by
  let q := posterior p x u
  have he (v : Space m) : joint p x y (u,v) =
      pdf q y v * (pdf p x u * loss p x u) +
        pdf p x u * (pdf q y v * loss q y v) := by
    simp only [joint,loss,density,log_mul (pdf_pos _ _ _).ne' (pdf_pos _ _ _).ne',q]
    ring
  simp_rw [he]
  rw [integral_add ((integrable_pdf q y).mul_const _)
      ((integrable_pdf_loss q y y).const_mul _),
    integral_mul_const, integral_pdf, one_mul, integral_const_mul, gaussian_eq]
  rfl

theorem chain :
    (∫ z, joint p x y z ∂volume.prod volume) = gaussian x p.prob + given p x y := by
  rw [integral_prod _ (joint_int p x y),given,integral_output,gaussian_eq,
    Entropy.entropy,← integral_add (integrable_pdf_loss p _ _)
      ((integrable_output _ _ _).mp (given_int p x y))]
  exact integral_congr_ae (ae_of_all _ (row p x y))

theorem stack_entropy :
    gaussian (fun i => stack (x i) (y i)) p.prob =
      gaussian x p.prob + given p x y := by
  rw [← chain,gaussian_eq]
  exact ((pack_volume n m).integral_comp' (fun z =>
    pdf p (fun i => stack (x i) (y i)) z * loss p (fun i => stack (x i) (y i)) z)).symm

theorem swap :
    gaussian x p.prob + given p x y = gaussian y p.prob + given p y x := by
  rw [← chain,← chain,integral_prod_symm _ (joint_int p x y),integral_prod _ (joint_int p y x)]
  simp_rw [joint_flip p x y]

end Six.SyncProbe
