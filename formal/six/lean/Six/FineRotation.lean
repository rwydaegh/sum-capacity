import Six.FineScore

/-! A diagonal Gaussian noise increment in standard coordinates.
Each coordinate has its own rotation angle. The two rotated vectors
are independent standard Gaussians. -/

noncomputable section

namespace Six.FineRotation

open MeasureTheory ProbabilityTheory InnerProductSpace Finset Real WithLp
open scoped RealInnerProductSpace

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis κ ℝ E)

def diag (a : κ → ℝ) : E →L[ℝ] E :=
  ∑ i, a i • rankOne ℝ (e i) (e i)

def proj (k : κ) : E →L[ℝ] E := rankOne ℝ (e k) (e k)

theorem proj_eq (k : κ) (x : E) : proj e k x = ⟪e k, x⟫ • e k := rfl

theorem proj_sq (k : κ) (x : E) : ‖proj e k x‖ ^ 2 = ⟪e k, x⟫ ^ 2 := by
  rw [proj_eq, norm_smul, e.orthonormal.1 k, mul_one, Real.norm_eq_abs, sq_abs]

theorem proj_inner (k : κ) (x y : E) : ⟪proj e k x, proj e k y⟫ = ⟪x, proj e k y⟫ := by
  rw [proj_eq, proj_eq, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 k, real_inner_comm x]
  ring

theorem diag_inner (a : κ → ℝ) (k : κ) (x : E) :
    ⟪e k, diag e a x⟫ = a k * ⟪e k, x⟫ := by
  classical
  simp only [diag, _root_.sum_apply, _root_.smul_apply, inner_sum,
    real_inner_smul_right, inner_right_rankOne_apply]
  simp [e.inner_eq_ite]

theorem proj_diag (a : κ → ℝ) (k : κ) (x : E) :
    proj e k (diag e a x) = a k • proj e k x := by
  rw [proj_eq, diag_inner, proj_eq, smul_smul]

theorem diag_symm (a : κ → ℝ) (x y : E) : ⟪diag e a x, y⟫ = ⟪x, diag e a y⟫ := by
  simp only [diag, _root_.sum_apply, _root_.smul_apply, sum_inner,
    real_inner_smul_left, inner_left_rankOne_apply, inner_sum, real_inner_smul_right,
    inner_right_rankOne_apply]

theorem diag_const (c : ℝ) (x : E) : diag e (fun _ => c) x = c • x := by
  apply e.repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, diag_inner,
    real_inner_smul_right]

def mix (a b : κ → ℝ) (p : E × E) := diag e a p.1 + diag e b p.2

def rotate (a b : κ → ℝ) (p : E × E) := (mix e a b p, diag e b p.1 - diag e a p.2)

variable {a b : κ → ℝ}

private theorem rotate_energy (h : ∀ i, (a i)^2 + (b i)^2 = 1) (u w : E) :
    ‖mix e a b (u,w)‖ ^ 2 + ‖diag e b u - diag e a w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  simp only [← e.sum_sq_inner_right, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mix, inner_add_right, inner_sub_right, diag_inner]
  linear_combination (⟪e i, u⟫ ^ 2 + ⟪e i, w⟫ ^ 2) * h i

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "γ₂" => Measure.prod (stdGaussian E) (stdGaussian E)

theorem rotate_law (h : ∀ i, (a i)^2 + (b i)^2 = 1) :
    HasLaw (rotate e a b) γ₂ γ₂ := by
  have hm : Measurable (rotate e a b) := by unfold rotate mix; fun_prop
  refine ⟨hm.aemeasurable, ?_⟩
  apply charFun_eq_prod_iff.mp
  intro t
  let u := toLp 2 (rotate e a b t.ofLp)
  calc
    _ = charFun ((γ₂).map (toLp 2)) u := by
      have hto : Measurable (toLp 2 : E × E → WithLp 2 (E × E)) :=
        (MeasurableEquiv.toLp 2 _).measurable
      rw [charFun_apply, charFun_apply, Measure.map_map hto hm,
        integral_map (hto.comp hm).aemeasurable (by fun_prop),
        integral_map hto.aemeasurable (by fun_prop)]
      apply integral_congr_ae
      filter_upwards with z
      simp only [Function.comp_apply, prod_inner_apply, u, rotate, mix, inner_add_left,
        inner_sub_left, inner_add_right, inner_sub_right, diag_symm]
      congr 3
      ring
    _ = _ := by
      simp only [charFun_prod, charFun_stdGaussian, u, rotate, ← Complex.exp_add]
      have he := congrArg (fun z : ℝ => (z : ℂ)) (rotate_energy e h t.ofLp.1 t.ofLp.2)
      push_cast at he
      congr 1
      linear_combination -he / 2

theorem mix_law (h : ∀ i, (a i)^2 + (b i)^2 = 1) :
    HasLaw (mix e a b) γ γ₂ :=
  measurePreserving_fst.hasLaw.fun_comp (rotate_law e h)

private theorem orthogonal {g : E → E} (hg : MemLp g 2 γ) (k : κ) :
    (∫ p : E × E, ⟪g p.1, proj e k p.2⟫ ∂γ₂) = 0 := by
  have hn : MemLp (fun x : E => x) 2 γ := IsGaussian.memLp_two_id
  have hp : MemLp (proj e k) 2 γ := hn.continuousLinearMap_comp _
  rw [integral_prod _ (Heat.pair_int (hg.comp_fst γ) (hp.comp_snd γ))]
  have hz : (∫ x, proj e k x ∂γ) = 0 := by
    rw [(proj e k).integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian,
      map_zero]
  simp_rw [integral_inner (hp.integrable (by simp)), hz, inner_zero_right, integral_zero]

/-- Regression of the kth component of the original standard noise
on the rotated observation. -/
theorem rotate_pair (k : κ) (h : ∀ i, (a i)^2 + (b i)^2 = 1)
    {g : E → E} (hg : MemLp g 2 γ) (c : ℝ) (m : E) :
    (∫ p, ⟪proj e k (c • p.1 - m), g (mix e a b p)⟫ ∂γ₂) =
      ∫ x, ⟪proj e k ((a k * c) • x - m), g x⟫ ∂γ := by
  have hn : MemLp (fun x : E => x) 2 γ := IsGaussian.memLp_two_id
  have hp : MemLp (proj e k) 2 γ := hn.continuousLinearMap_comp _
  have hi : Integrable (fun p : E × E => ⟪proj e k ((a k * c) • p.1 - m), g p.1⟫) γ₂ :=
    (Heat.pair_int (((hn.const_smul (a k * c)).sub (memLp_const m)).continuousLinearMap_comp
      (proj e k)) hg).comp_fst γ
  have hj : Integrable (fun p : E × E => ⟪g p.1, proj e k p.2⟫) γ₂ :=
    Heat.pair_int (hg.comp_fst γ) (hp.comp_snd γ)
  calc
    _ = ∫ p : E × E, ⟪proj e k ((a k * c) • p.1 - m), g p.1⟫ +
        (b k * c) * ⟪g p.1, proj e k p.2⟫ ∂γ₂ := by
      refine Eq.trans ?_ ((rotate_law e h).integral_comp
        (hi.fun_add (hj.const_mul (b k * c))).aestronglyMeasurable)
      apply integral_congr_ae
      filter_upwards with p
      dsimp only [rotate, Function.comp_apply]
      rw [real_inner_comm (proj e k (diag e b p.1 - diag e a p.2)) (g (mix e a b p))]
      simp only [mix, map_sub, map_smul, map_add, proj_diag, inner_sub_left,
        inner_add_left, real_inner_smul_left]
      linear_combination -(c * ⟪proj e k p.1, g (diag e a p.1 + diag e b p.2)⟫) * h k
    _ = _ := by
      rw [integral_add hi (hj.const_mul _), integral_const_mul, orthogonal e hg k,
        mul_zero, add_zero, integral_fun_fst (fun x => ⟪proj e k ((a k * c) • x - m), g x⟫),
        probReal_univ, one_smul]

end Six.FineRotation
