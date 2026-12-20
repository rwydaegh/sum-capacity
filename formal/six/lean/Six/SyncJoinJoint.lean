import Six.SyncJoinRegression
import Six.SyncPosterior

/-! Realize the joint residual from the entropy identity in the
Gaussian Hilbert space. Its weighted norm accounts for the complete
loss after removing the coefficient of the posterior cross term. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative Letters.ShiftLaw MMSE Real Finset Filter Sync
open scoped RealInnerProductSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}

theorem scalar_mean (p : Law ι) (u v : ι → Space n) (y : Space n) (i : Fin n) :
    mean p u y v i = estimate p u (fun a => v a i) y := by
  change EuclideanSpace.proj i (∑ a, post p u y a • v a) = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => rfl

variable (p : Law ι) (q : Law κ) (x : ι → Space n) (z : κ → Space n)
  (h s : Fin n → ℝ) (i : Fin n)

local notation "γ" => stdGaussian (Space n)
local notation "P" => mix p q
local notation "U" => sumCenters x z

def jointError (ab : ι × κ) : Noise n :=
  datum n (x ab.1 i) + datum n (z ab.2 i) + errorNoise i -
    ((1+h i) • fit P U (fun j => x j.1 i) ab + (1+s i) • fit P U (fun j => z j.2 i) ab)

theorem errorNoise_ae : ⇑(errorNoise i) =ᵐ[γ] fun w => w i := by
  have he : ⇑(errorNoise i) =ᵐ[γ] fun w => ⟪axes n i,w⟫ := (HeatBlocks.noise_lp (axes n) i).coeFn_toLp
  simpa only [axes,EuclideanSpace.basisFun_inner] using he

theorem joint_ae (ab : ι × κ) :
    ⇑(jointError p q x z h s i ab) =ᵐ[γ] fun w => residual p q x z h s (U ab+w) i := by
  let a := datum n (x ab.1 i)
  let b := datum n (z ab.2 i)
  let c := fit P U (fun j => x j.1 i) ab
  let d := fit P U (fun j => z j.2 i) ab
  let e := (1+h i) • c
  let f := (1+s i) • d
  filter_upwards [Lp.coeFn_sub (a+b+errorNoise i) (e+f),Lp.coeFn_add (a+b) (errorNoise i),
    Lp.coeFn_add a b,Lp.coeFn_add e f,Lp.coeFn_smul (1+h i) c,Lp.coeFn_smul (1+s i) d,
    datum_ae n (x ab.1 i),datum_ae n (z ab.2 i),errorNoise_ae i,
    fit_ae P U (fun j => x j.1 i) ab,fit_ae P U (fun j => z j.2 i) ab]
    with w hw h₁ h₂ h₃ h₄ h₅ hx hz hn hc hd
  refine hw.trans ?_
  simp only [Pi.sub_apply,h₁,h₂,h₃,Pi.add_apply]
  unfold e f
  rw [h₄,h₅,Pi.smul_apply,Pi.smul_apply]
  unfold a b c d
  rw [hx,hz,hn,hc,hd]
  simp only [Sync.residual,scalar_mean,sumCenters,PiLp.add_apply,smul_eq_mul]

def jointRow := Block.tensor p q (fun a b => jointError p q x z h s i (a,b))

theorem joint_square :
    Integrable (fun y => Entropy.pdf P U y * (residual p q x z h s y i)^2) ∧
    ‖jointRow p q x z h s i‖^2 =
      ∫ y, Entropy.pdf P U y * (residual p q x z h s y i)^2 := by
  let F := fun y => (residual p q x z h s y i)^2
  have ht (ab : ι × κ) : Integrable (fun w => F (U ab + w)) γ :=
    ((Lp.memLp (jointError p q x z h s i ab)).ae_eq (joint_ae p q x z h s i ab)).integrable_sq
  have hi := integrable_finsetSum univ fun ab _ => (atom_transfer P U ab F (ht ab)).1
  have he := atom_expectation P U (fun _ => F) ht
  simp only [← sum_mul] at hi he
  refine ⟨hi,Eq.trans ?_ he⟩
  rw [← real_inner_self_eq_norm_sq,jointRow,Block.tensor_inner,Fintype.sum_prod_type]
  simp only [mix,real_inner_self_eq_norm_sq,mul_sum,mul_assoc]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [noise_norm _ (joint_ae p q x z h s i (a,b))]

theorem loss_rows (r : Fin n → ℝ) (c : ℝ) :
    Sync.loss p q x z h s r c =
      (∑ j, r j * ‖jointRow p q x z h s j‖^2) + c * gamma p q x z := by
  have hi (j : Fin n) : Integrable
      (fun y => r j * (Entropy.pdf P U y * (residual p q x z h s y j)^2)) :=
    (joint_square p q x z h s j).1.const_mul _
  have hg : Integrable (fun y => c * (Entropy.pdf P U y * swapGap p q x z y)) :=
    (integrable_swapGap p q x z).const_mul _
  simp_rw [fun j => (joint_square p q x z h s j).2,← integral_const_mul]
  rw [gamma,← integral_const_mul,← integral_finsetSum _ (fun j _ => hi j),
    ← integral_add (integrable_finsetSum _ (fun j _ => hi j)) hg]
  simp only [Sync.loss,mul_add,mul_sum,mul_left_comm (Entropy.pdf _ _ _) (r _),
    mul_left_comm (Entropy.pdf _ _ _) c]

end Six.SyncJoin
