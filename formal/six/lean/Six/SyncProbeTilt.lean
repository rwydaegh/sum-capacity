import Six.LabelBounds
import Six.SyncProbePosterior

/-! A direct entropy estimate for the auxiliary Gaussian probe. We
compare the density at each center with an exponentially tilted mixture
and only then average over the centers. -/

noncomputable section
namespace Six.SyncProbe

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
  MeasureTheory ProbabilityTheory Label Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n m : ℕ}

variable (p : Law ι) (x : ι → Space n)

theorem pdf_const (u y : Space n) :
    pdf p (fun _ => u) y = GaussianList.pdf 1 (y-u) := by
  change (∑ i, atom p (fun _ => u) i y) = _
  simp only [GaussianBlock.atom_eq,← sum_mul,p.total,one_mul]

theorem entropy_const (u : Space n) :
    Entropy.entropy p (fun _ => u) = (n:ℝ)*(1+log (2*π))/2 := by
  unfold Entropy.entropy loss
  simp_rw [pdf_const]
  rw [integral_sub_right_eq_self (fun g : Space n => GaussianList.pdf 1 g *
    -log (GaussianList.pdf 1 g)), GaussianChannel.gaussian_entropy (Space n) one_pos,mul_one]
  simp only [Space,finrank_euclideanSpace_fin]
  ring

theorem cross_lower (u : Space n) :
    (n:ℝ)*(1+log (2*π))/2 + ‖u‖^2/2 - logLaplace p (fun i => ⟪u,x i⟫) ≤
      Entropy.cross p (fun _ => u) x := by
  let t := tilt p (fun i => ⟪u,x i⟫)
  let a := logLaplace p (fun i => ⟪u,x i⟫) + ‖u‖^2/2
  have he (y : Space n) :
      pdf t (fun _ => u) y * loss t (fun i => x i + u) y =
        pdf p (fun _ => u) y * loss p x y - pdf p (fun _ => u) y * ⟪u,y⟫ +
        pdf p (fun _ => u) y * a := by
    unfold loss t a
    rw [tilt_pdf,log_mul (pdf_pos _ _ _).ne' (exp_pos _).ne',log_exp]
    simp only [pdf_const]
    ring
  have h := entropy_le_cross t (fun _ => u) (fun i => x i + u)
  rw [entropy_const,Entropy.cross] at h
  simp_rw [he] at h
  obtain ⟨hi,hj⟩ := pdf_inner p (fun _ => u) u
  rw [← sum_mul,p.total,one_mul,real_inner_self_eq_norm_sq] at hj
  have hi₀ : Integrable (fun y => pdf p (fun _ => u) y * loss p x y - pdf p (fun _ => u) y * ⟪u,y⟫) :=
    (integrable_pdf_loss p (fun _ => u) x).sub hi
  rw [integral_add hi₀
      ((integrable_pdf p (fun _ => u)).mul_const a),
    integral_sub (integrable_pdf_loss p (fun _ => u) x) hi,
    hj,integral_mul_const,integral_pdf,one_mul] at h
  unfold a at h
  unfold Entropy.cross
  linarith only [h]

theorem mixture_lower :
    (n:ℝ)*(1+log (2*π))/2 + (∑ i, p.prob i * ‖x i‖^2)/2 -
      (∑ i, p.prob i * logLaplace p (fun j => ⟪x i,x j⟫)) ≤ gaussian x p.prob := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (cross_lower p x (x i)) (p.nonneg i))
  rw [show (∑ i, p.prob i * ((n:ℝ)*(1+log (2*π))/2 + ‖x i‖^2/2 -
      logLaplace p (fun j => ⟪x i,x j⟫))) =
      (n:ℝ)*(1+log (2*π))/2 + (∑ i, p.prob i * ‖x i‖^2)/2 -
        (∑ i, p.prob i * logLaplace p (fun j => ⟪x i,x j⟫)) by
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    rw [← sum_mul,p.total,one_mul]
    simp only [← mul_div_assoc,← sum_div]] at h
  have hi (i : ι) : Integrable (fun y =>
      p.prob i * (pdf p (fun _ => x i) y * loss p x y)) :=
    (integrable_pdf_loss p (fun _ => x i) x).const_mul _
  have hid : (∑ i, p.prob i * Entropy.cross p (fun _ => x i) x) = gaussian x p.prob := by
    simp only [Entropy.cross,← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ => hi i),gaussian_eq]
    apply integral_congr_ae
    filter_upwards with y
    change _ = (∑ i, atom p x i y) * loss p x y
    simp only [pdf_const,GaussianBlock.atom_eq,sum_mul,mul_assoc]
  exact le_trans h hid.le




open SyncJoin
variable (y : ι → Space m)

/-- The pure-noise entropy is a lower bound for every mixture. -/
theorem lower : floorH n ≤ gaussian x p.prob := by
  let l : Split p ι := {
    weight := p
    post := fun i => ⟨fun j => if j = i then 1 else 0, fun j => by split <;> norm_num, by simp⟩
    mix := fun i => by simp }
  have he (i : ι) : gaussian x (l.post i).prob = floorH n := by
    have hp (z : Space n) : pdf (l.post i) x z = pdf p (fun _ => x i) z := by
      rw [pdf_const]
      change (∑ j, atom (l.post i) x j z) = _
      simp [GaussianBlock.atom_eq,l]
    rw [gaussian_eq,← show Entropy.entropy p (fun _ => x i) = floorH n from entropy_const p _]
    simp only [Entropy.entropy,loss,hp]
  have h := l.outputInfo_nonneg x
  simp_rw [Split.outputInfo,he] at h
  rw [← sum_mul,l.weight.total,one_mul] at h
  linarith only [h]

theorem given_bounds :
    floorH m ≤ given p x y ∧ given p x y ≤ floorH m + energy p y/2 := by
  let : IsProbabilityMeasure (output p x) := output_probability p x
  have hh : (∫ _ : Space n, floorH m ∂output p x) = floorH m := by simp
  have hu (z : Space n) :
      gaussian y (posterior p x z).prob ≤ floorH m + avg (posterior p x z)
        (fun i => ‖y i‖^2)/2 := by
    simpa only [sub_zero] using upper (posterior p x z) y 0
  have hi := given_int p x y
  have hj := (avg_int p x (fun i => ‖y i‖^2)).div_const (2:ℝ)
  refine ⟨hh.symm.le.trans (integral_mono (integrable_const _) hi
    (fun z => lower (posterior p x z) y)),?_⟩
  have h := integral_mono hi ((integrable_const (floorH m)).fun_add hj) hu
  rw [integral_add (integrable_const _) hj,hh,integral_div,avg_bary] at h
  exact h

theorem stack_bounds :
    let G := gaussian (fun i => stack (x i) (y i)) p.prob
    gaussian y p.prob + floorH n ≤ G ∧ G ≤ gaussian y p.prob + floorH n + energy p x/2 := by
  dsimp only
  rw [stack_entropy,swap]
  obtain ⟨hl,hu⟩ := given_bounds p y x
  constructor <;> linarith only [hl,hu]

variable {p}

theorem stack_info (l : Split p α) :
    l.outputInfo (fun i => stack (x i) (y i)) ≤ l.outputInfo y + energy p x := by
  have h := sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left
    (stack_bounds (l.post a) x y).1 (l.weight.nonneg a))
  simp only [mul_add,sum_add_distrib,← sum_mul,l.weight.total,one_mul] at h
  unfold Split.outputInfo
  linarith only [h,(stack_bounds p x y).2]

end Six.SyncProbe
