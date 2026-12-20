import Six.SyncProjectNoise
import Six.SyncJoinLift
import Letters.LinearChaos

/-! Factor a diagonal Gaussian channel through one scalar correlation.
Two extra standard Gaussians let us use the scalar first-order
contraction even though the direct heats are all different. -/

noncomputable section
namespace Six.SyncJoin
open MeasureTheory ProbabilityTheory Letters Letters.Channel FineRotation Real
open scoped RealInnerProductSpace

variable {n : ℕ}
local notation "γ" => stdGaussian (Space n)
local notation "γ₂" => Measure.prod (stdGaussian (Space n)) (stdGaussian (Space n))
local notation "γ₄" => Measure.prod γ₂ γ₂

private theorem mix_coord (a b : Fin n → ℝ) (x : Space n × Space n) (i : Fin n) :
    mix (axes n) a b x i = a i * x.1 i + b i * x.2 i := by
  have ha := diag_inner (axes n) a i x.1
  have hb := diag_inner (axes n) b i x.2
  simp only [axes,EuclideanSpace.basisFun_inner] at ha hb
  simp only [axes,mix,PiLp.add_apply,ha,hb]

theorem diagonal_pairing {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {a b : Fin n → ℝ} (hu : ∀ i, (a i)^2 + (b i)^2 = 1)
    (hb : ∀ i, 0 < b i) (ha : ∀ i, (a i)^2 ≤ t^2)
    {f g : Space n → ℝ} (hf : MemLp f 2 γ) (hg : MemLp g 2 γ)
    (hz : (∫ z, f z ∂γ) = 0) :
    |∫ z, f z.1 * g (mix (axes n) a b z) ∂γ₂| ≤
      t * √(∫ z, g z ^ 2 ∂γ) * √(∫ z, f z ^ 2 ∂γ) := by
  let c := fun i => a i / t
  let d := fun i => √(1 - (c i)^2)
  let r := √(1-t^2)
  have hr : r^2 = 1-t^2 := sq_sqrt (by nlinarith)
  have hc (i) : (c i)^2 + (d i)^2 = 1 := by
    have hl : (c i)^2 ≤ 1 := by
      rw [show (c i)^2 = (a i)^2 / t^2 from div_pow _ _ _, div_le_one (by positivity)]
      exact ha i
    rw [show (d i)^2 = _ from sq_sqrt (sub_nonneg.mpr hl)]
    ring
  let e := fun i => c i * r / b i
  let k := fun i => d i / b i
  have he (i) : (e i)^2 + (k i)^2 = 1 := by
    dsimp only [e,k]
    rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 (hb i).ne'),mul_pow,hr]
    have hct : (c i)^2 * t^2 = (a i)^2 := by
      rw [← mul_pow,show c i * t = a i from div_mul_cancel₀ _ ht.ne']
    linarith only [hu i,hc i,hct]
  let R := fun z : Space n × Space n => (t • z.1 + r • z.2,r • z.1 - t • z.2)
  have hR : MeasurePreserving R γ₂ γ₂ := by
    refine ⟨by unfold R; fun_prop,?_⟩
    have h := (rotate_law (axes n) (a := fun _ => t) (b := fun _ => r)
      (fun _ => by linarith only [hr])).map_eq
    have heq : R = FineRotation.rotate (axes n) (fun _ => t) (fun _ => r) := by
      funext p
      simp only [R,FineRotation.rotate,mix,diag_const]
    rw [heq]
    exact h
  have mp (u v : Fin n → ℝ) (h : ∀ i, (u i)^2 + (v i)^2 = 1) :
      MeasurePreserving (mix (axes n) u v) γ₂ γ :=
    ⟨by unfold mix; fun_prop,(mix_law (axes n) h).map_eq⟩
  let L := fun p : (Space n × Space n) × (Space n × Space n) =>
    ((R p.2).1,mix (axes n) e k ((R p.2).2,p.1.1))
  have hL : MeasurePreserving L γ₄ γ₂ :=
    ((MeasurePreserving.id γ).prod (mp e k he)).comp
      ((measurePreserving_prodAssoc γ γ γ).comp
        ((hR.prod measurePreserving_fst).comp Measure.measurePreserving_swap))
  have hmix (p) : mix (axes n) a b (L p) = mix (axes n) c d (p.2.1,p.1.1) := by
    apply PiLp.ext
    intro i
    simp only [mix_coord,L,R,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,
      smul_eq_mul,e,k,c]
    field_simp [(hb i).ne',ht.ne']
    ring_nf
    linear_combination a i * p.2.1 i * hr
  let φ := fun z : Space n × Space n => g (mix (axes n) c d z.swap)
  let ψ := fun z : Space n × Space n => f z.2
  have hφ : MemLp φ 2 γ₂ := hg.comp_measurePreserving
    ((mp c d hc).comp Measure.measurePreserving_swap)
  have hψ : MemLp ψ 2 γ₂ := hf.comp_snd _
  have hψ₀ : (∫ z, ψ z ∂γ₂) = 0 := by
    simpa only [ψ,integral_fun_snd,probReal_univ,one_smul] using hz
  have hχ := LinearChaos.side_contraction hφ hψ hψ₀ ht ht'
  have heq : (∫ z, ‖φ z‖ ^ 2 ∂γ₂) = ∫ z, g z ^ 2 ∂γ := by
    simp only [Real.norm_eq_abs,sq_abs]
    exact ((mp c d hc).comp Measure.measurePreserving_swap).hasLaw.integral_comp
      hg.integrable_sq.aestronglyMeasurable
  have heq' : (∫ z, ‖ψ z‖ ^ 2 ∂γ₂) = ∫ z, f z ^ 2 ∂γ := by
    simp only [ψ,Real.norm_eq_abs,sq_abs]
    rw [integral_fun_snd (fun z => f z ^ 2),probReal_univ,one_smul]
  rw [heq,heq'] at hχ
  have hI : Integrable (fun z => f z.1 * g (mix (axes n) a b z)) γ₂ :=
    (hf.comp_fst _).integrable_mul (hg.comp_measurePreserving (mp a b hu))
  rw [← hL.hasLaw.integral_comp hI.aestronglyMeasurable]
  refine Eq.trans_le (congrArg abs (integral_congr_ae ?_)) hχ
  filter_upwards with p
  simp only [Function.comp_apply,hmix,Real.inner_apply]
  exact mul_comm _ _


variable {ι : Type} [Fintype ι]
open Letters.Entropy Filter Finset

theorem law_cauchy (p : Law ι) (v w : ι → ℝ) :
    (∑ a, p.prob a * (v a * w a))^2 ≤
      (∑ a, p.prob a * (v a)^2) * ∑ a, p.prob a * (w a)^2 := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun a => √(p.prob a) * v a)
    (fun a => √(p.prob a) * w a)
  have he (a : ι) : √(p.prob a) * v a * (√(p.prob a) * w a) = p.prob a * (v a * w a) := by
    rw [mul_mul_mul_comm, ← sq, sq_sqrt (p.nonneg a)]
  simpa only [he,mul_pow,sq_sqrt (p.nonneg _)] using hh

theorem attenuate {K : Fin n → ℝ} {β M : ℝ} (hk : ∀ i, 0 < K i)
    (hm : ∀ i, K i ≤ M) (hb : 0 < β) (hM : 0 < M) (f : Noise n)
    (hf : (∫ z, f z ∂γ) = 0) {g : Space n → ℝ} (hg : MemLp g 2 γ) :
    |∫ z, f z.1 * g (SyncProject.noise K β z) ∂γ₂| ≤
      √(M/β) * ‖f‖ * √(∫ z, g z ^ 2 ∂γ) := by
  let t := √(M/(M+β))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := by
    unfold t
    rw [Real.sqrt_lt' one_pos,one_pow]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hu (i) : 0 < SyncProject.b K β i := by
    have := hk i
    unfold SyncProject.b
    positivity
  have ha (i) : (SyncProject.a K β i)^2 ≤ t^2 := by
    have := hk i
    unfold t
    rw [SyncProject.a_eq K β hk hb.le,div_pow,sq_sqrt (hk i).le,sq_sqrt (by positivity),
      sq_sqrt (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (hm i) hb.le]
  have he := diagonal_pairing ht ht' (SyncProject.unit K β hk hb.le) hu ha (Lp.memLp f) hg hf
  rw [← noise_norm f (Filter.EventuallyEq.rfl)] at he
  rw [Real.sqrt_sq (norm_nonneg _),mul_right_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt (div_le_div_of_nonneg_left hM.le hb (le_add_of_nonneg_left hM.le)))
    (norm_nonneg _)) (sqrt_nonneg _))

set_option maxHeartbeats 500000 in
theorem attenuate_rows (p : Law ι) (U : ι → Space n) {K : Fin n → ℝ} {β M : ℝ}
    (hk : ∀ i, 0 < K i) (hm : ∀ i, K i ≤ M) (hb : 0 < β) (hM : 0 < M)
    (f : Noise n) (hf : (∫ z, f z ∂γ) = 0) (g : Space n → ℝ)
    (hg : ∀ j, MemLp (fun z => g (SyncProject.star U K β j + z)) 2 γ) :
    |∑ j, p.prob j * ∫ z, f z.1 * g (SyncProject.sample U K β j z) ∂γ₂| ≤
      √(M/β) * ‖f‖ * √(∑ j, p.prob j * ∫ z, g (SyncProject.star U K β j + z)^2 ∂γ) := by
  let v := fun j => ∫ z, g (SyncProject.star U K β j + z)^2 ∂γ
  have hv (j) : 0 ≤ v j := integral_nonneg fun _ => sq_nonneg _
  let a := √(M/β) * ‖f‖
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ j, p.prob j * (a * √(v j))) ?_ ?_)
  · refine sum_le_sum fun j _ => ?_
    rw [abs_mul,abs_of_nonneg (p.nonneg _)]
    have he := attenuate hk hm hb hM f hf (g := fun z => g (SyncProject.star U K β j + z)) (hg j)
    exact mul_le_mul_of_nonneg_left he (p.nonneg j)
  · change _ ≤ a * √(∑ j, p.prob j * v j)
    have h₀ : 0 ≤ ∑ j, p.prob j * v j :=
      sum_nonneg fun j _ => mul_nonneg (p.nonneg _) (hv _)
    apply le_of_sq_le_sq _ (mul_nonneg (by unfold a; positivity) (sqrt_nonneg _))
    rw [mul_pow,sq_sqrt h₀]
    simpa only [sq_sqrt (hv _),← sum_mul,p.total,one_mul] using
      law_cauchy p (fun _ => a) (fun j => √(v j))

end Six.SyncJoin

