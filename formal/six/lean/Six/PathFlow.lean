import Six.PathData
import Six.PathSquare
import Six.PathTangent

/-! The one-block amplitude comparison for a finite conditional residual.
The noise variance and its Gaussian reference always differ by the same
amount, so their two derivatives coincide. -/

noncomputable section

namespace Six.PathFlow

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
open MeasureTheory ProbabilityTheory Real Set Finset

def target (B g u : ℝ) := EulerPath.T B (g*B) 1 u
def actual (B g u : ℝ) := g + (target B g u - g*B)
def correction (n : ℕ) (B eZ eQ u : ℝ) := n * log (B*u) + eZ / (B*u) + u*eQ/B

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {B g η u v E E' t T : ℝ}

theorem target_eq (B g u : ℝ) : target B g u = B*u - (B-g*B)*u^2 := by
  simp [target, EulerPath.T, EulerPath.beta]

theorem target_one (B g : ℝ) : target B g 1 = g * B := by
  rw [target_eq]
  ring

theorem actual_one (B g : ℝ) : actual B g 1 = g := by
  simp [actual, target_one]

theorem target_deriv (B g u : ℝ) :
    HasDerivAt (target B g) (-EulerPath.speed B (g*B) 1 u) u :=
  EulerPath.T_deriv _ _ _ _

theorem actual_deriv (B g u : ℝ) :
    HasDerivAt (actual B g) (-EulerPath.speed B (g*B) 1 u) u :=
  ((target_deriv B g u).sub_const (g*B)).const_add g

theorem speed_eq (B g : ℝ) (hu : 0 < u) :
    -EulerPath.speed B (g*B) 1 u = 2 * target B g u / u - B := by
  rw [target_eq, EulerPath.speed, EulerPath.beta]
  field_simp
  ring

theorem target_anti (hB : 0 < B) (hgη : g ≤ η) (hη : η ≤ 1/32) :
    AntitoneOn (target B g) (Icc (1-2*η) 1) := by
  have ha : g*B ≤ B/8 := by
    linarith only [mul_le_mul_of_nonneg_right (show g ≤ 1/8 by linarith) hB.le]
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun u _ => (target_deriv B g u).continuousAt.continuousWithinAt)
    (fun u _ => (target_deriv B g u).differentiableAt.differentiableWithinAt) ?_
  intro u hu
  rw [(target_deriv B g u).deriv]
  have hb := (EulerPath.beta_bounds (k := 1) (by norm_num) one_le_two hη (interior_subset hu)).1
  exact neg_nonpos.mpr ((by positivity : 0 ≤ B/4).trans
    (EulerPath.speed_lower hB ha (by norm_num : (1:ℝ)/2 ≤ 1) hb))

theorem positive (hB : 0 < B) (hg : 0 < g) (hgη : g ≤ η) (hη : η ≤ 1/32)
    (hu : u ∈ Icc (1-2*η) 1) :
    0 < u ∧ 0 < actual B g u ∧ 0 < target B g u := by
  have ht := target_anti hB hgη hη hu (right_mem_Icc.mpr (by linarith)) hu.2
  rw [target_one] at ht
  exact ⟨by linarith only [hu.1, hη], add_pos_of_pos_of_nonneg hg (sub_nonneg.mpr ht),
    (mul_pos hg hB).trans_le ht⟩

theorem correction_deriv (n : ℕ) (eZ eQ : ℝ) (hB : 0 < B) (hu : 0 < u) :
    HasDerivAt (correction n B eZ eQ)
      (n/u - eZ/(B*u^2) + eQ/B) u := by
  have h := (hasDerivAt_id' u).const_mul B
  have hp := (mul_pos hB hu).ne'
  convert! (((h.log hp).const_mul (n : ℝ)).add ((hasDerivAt_const u eZ).fun_div h hp)).add
    (((hasDerivAt_id' u).mul_const eQ).div_const B) using 1
  field_simp
  ring

namespace Model

variable (d : Model n ι κ)

/-- The moment correction for the true residual is constant along the path. -/
theorem eZ_actual (B g u : ℝ) :
    d.eZ (actual B g u) (target B g u) = d.eZ g (g*B) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [Heat.moment, Space, finrank_euclideanSpace_fin, actual]
  ring

def f (B g u : ℝ) :=
  Heat.H d.joint (d.centers u) (actual B g u) -
    correction n B (d.eZ g (g*B)) (d.eQ B (g*B)) u

def fstar (B g u : ℝ) :=
  Heat.H d.p (d.star u) (target B g u) - correction n B 0 (d.eQ B (g*B)) u

theorem D_nonneg (ht : 0 < t) (hT : 0 < T) : 0 ≤ d.D t T := by
  refine sum_nonneg fun i _ => mul_nonneg (d.p.nonneg i) ?_
  have h := scaledEntropy_cap (d.q i) (d.X i) (sqrt_pos.mpr ht) hT
  rw [sq_sqrt ht.le, log_mul (by positivity) hT.ne',
    log_mul (by positivity) (exp_pos 1).ne', log_exp] at h
  unfold Heat.D Heat.H Heat.moment
  field_simp at h ⊢
  linarith only [h]

theorem J_nonneg (ht : 0 < t) (hT : 0 < T) : 0 ≤ d.J t T := by
  apply nonneg_of_mul_nonneg_right _ hT
  rw [J, mul_sum]
  refine (d.D_nonneg ht hT).trans (sum_le_sum fun i _ => ?_)
  rw [mul_left_comm T]
  exact mul_le_mul_of_nonneg_left (Heat.D_le_mul_J (d.q i) (d.X i) ht hT) (d.p.nonneg i)

theorem F2_eq (t : ℝ) (hT : 0 < T) :
    d.F2 t = d.J t T + n/T - d.eZ t T / T^2 := by
  have he : (n : ℝ)/T = ∑ i, d.p.prob i * (n/T) := by
    rw [← sum_mul, d.p.total, one_mul]
  rw [F2, J, eZ, he, Finset.sum_div, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Heat.J, Space, finrank_euclideanSpace_fin]
  field_simp
  ring

private theorem offset_eq (B g u : ℝ) :
    g*B-g + actual B g u = target B g u := by unfold actual; ring

/-- Adding residual heat reduces the relative Fisher information after
multiplication by the square of the reference variance. -/
theorem projection (hB : 0 < B) (hg : 0 < g) (hgη : g ≤ η) (hη : η ≤ 1/32) :
    MonotoneOn (fun u => target B g u ^ 2 * d.J (actual B g u) (target B g u))
      (Icc (1-2*η) 1) := by
  intro u hu v hv huv
  obtain ⟨_, ht, hT⟩ := positive hB hg hgη hη hv
  have hs : actual B g v ≤ actual B g u := by
    unfold actual
    exact add_le_add_right (sub_le_sub (target_anti hB hgη hη hu hv huv) le_rfl) _
  have hp : 0 < g*B-g + actual B g v := by rwa [offset_eq]
  simp only [J, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := Heat.J_contraction (d.q i) (d.X i) ht hp hs
  rw [offset_eq, offset_eq] at hi
  rw [mul_left_comm _ (d.p.prob i), mul_left_comm _ (d.p.prob i)]
  exact mul_le_mul_of_nonneg_left hi (d.p.nonneg i)

/-- The divergence drop along the path is the speed times the
conditional relative Fisher information. -/
theorem drop (ht : 0 < actual B g u) (hT : 0 < target B g u) :
    HasDerivAt (fun v => d.D (actual B g v) (target B g v))
      (EulerPath.speed B (g*B) 1 u * d.J (actual B g u) (target B g u)) u := by
  have hp : 0 < g*B-g + actual B g u := by rwa [offset_eq]
  have hi (i : ι) := ((Heat.D_derivative (d.q i) (d.X i) ht hp).comp u
    (actual_deriv B g u)).const_mul (d.p.prob i)
  simp only [Function.comp_def, offset_eq, neg_mul_neg, mul_comm (Heat.J _ _ _ _)] at hi
  simp only [D, J, mul_sum, mul_left_comm (EulerPath.speed _ _ _ _) (d.p.prob _)]
  exact HasDerivAt.fun_sum fun i _ => hi i

theorem centers_deriv (u : ℝ) : HasDerivAt d.centers (d.Q ∘ Prod.fst) u := by
  have h := (((hasDerivAt_id' u).smul_const (d.Q ∘ (@Prod.fst ι κ))).const_add
    (d.V ∘ Prod.fst)).add_const (fun ij => d.X ij.1 ij.2)
  rw [one_smul] at h
  exact h

theorem star_deriv (u : ℝ) : HasDerivAt d.star d.Q u := by
  have h := ((hasDerivAt_id' u).smul_const d.Q).const_add d.V
  rw [one_smul] at h
  exact h

/-- The derivative before applying the score square inequality. -/
def F (B g u : ℝ) :=
  -EulerPath.speed B (g*B) 1 u * scaledFisher (√(actual B g u)) d.joint (d.centers u) +
    2 * pairing d.joint (d.centers u) (d.Q ∘ Prod.fst) (actual B g u) -
    (n/u - d.eZ g (g*B)/(B*u^2) + d.eQ B (g*B)/B)

theorem flow (hB : 0 < B) (hu : 0 < u) (ht : 0 < actual B g u) :
    HasDerivAt (d.f B g) (d.F B g u) u :=
  (Heat.H_path d.joint (d.centers_deriv u) (actual_deriv B g u) ht).sub
    (correction_deriv n _ _ hB hu)

theorem square (hB : 0 < B) (hu : 0 < u) (ht : 0 < actual B g u) (hT : 0 < target B g u) :
    d.F B g u ≤ target B g u ^ 2 * d.J (actual B g u) (target B g u) / (B*u^2) := by
  have hF := d.F2_eq (actual B g u) hT
  rw [d.eZ_actual] at hF
  exact EulerPath.square_le hB hu hT (d.square_nonneg u B _ ht) hF
    (show d.Q2 = d.eQ B (g*B) + n*(B-g*B) from (sub_add_cancel _ _).symm)
    (target_eq _ _ _) (speed_eq B g hu)

theorem flow_star (hB : 0 < B) (hu : 0 < u) (hT : 0 < target B g u) :
    HasDerivAt (d.fstar B g) (-d.R B u (target B g u)) u := by
  have he := EulerPath.square_star hB hu hT (d.square_star_eq u B _ hu hT) rfl
    (show d.Q2 = d.eQ B (g*B) + n*(B-g*B) from (sub_add_cancel _ _).symm)
    (target_eq _ _ _) (speed_eq B g hu)
  rw [← he]
  have h := correction_deriv n 0 (d.eQ B (g*B)) hB hu
  rw [zero_div, sub_zero] at h
  exact (Heat.H_path d.p (d.star_deriv u) (target_deriv B g u) hT).sub h

theorem R_nonneg (hB : 0 < B) (u T : ℝ) : 0 ≤ d.R B u T :=
  mul_nonneg hB.le (sum_nonneg fun i _ => mul_nonneg (d.p.nonneg i)
    (integral_nonneg fun _ => sq_nonneg _))

/-- The measured quantities of the path supply a single-block comparison. -/
def single (hB : 0 < B) (hg : 0 < g) (hgη : g ≤ η) (hη : η ≤ 1/32)
    (hE : d.D g (g*B) ≤ E)
    (hE' : ∀ u ∈ Icc (1-2*η) (1-η), d.D (actual B g u) (target B g u) ≤ E') :
    EulerPath.Single B g η E E' (d.f B g) (d.fstar B g) where
  F := d.F B g
  D := fun u => d.D (actual B g u) (target B g u)
  J := fun u _ => d.J (actual B g u) (target B g u)
  R := fun u _ => d.R B u (target B g u)
  nonneg u hu _ := by
    obtain ⟨_, ht, hT⟩ := positive hB hg hgη hη hu
    exact d.J_nonneg ht hT
  projection _ := d.projection hB hg hgη hη
  flow u h := by
    obtain ⟨hu, ht, _⟩ := positive hB hg hgη hη h
    exact d.flow hB hu ht
  square u h := by
    obtain ⟨hu, ht, hT⟩ := positive hB hg hgη hη h
    simpa [target, EulerPath.T, EulerPath.beta] using d.square hB hu ht hT
  drop u h := by
    have hu : u ∈ Icc (1-2*η) 1 := ⟨by linarith only [h.1, hgη, hg], h.2⟩
    obtain ⟨_, ht, hT⟩ := positive hB hg hgη hη hu
    simpa using d.drop ht hT
  initial := by simpa only [actual_one, target_one] using hE
  lower := by
    have hu : 1-g ∈ Icc (1-2*η) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨_, ht, hT⟩ := positive hB hg hgη hη hu
    exact d.D_nonneg ht hT
  star u h := by
    have hv : u ∈ Icc (1-2*η) 1 := ⟨h.1, by linarith only [h.2, hgη, hg]⟩
    obtain ⟨hu, _, hT⟩ := positive hB hg hgη hη hv
    simpa using d.flow_star hB hu hT
  star_nonneg u _ _ := d.R_nonneg hB _ _
  tangent u h := by
    have hv : u ∈ Icc (1-2*η) 1 := ⟨h.1, by linarith only [h.2, hgη, hg]⟩
    obtain ⟨hu, ht, hT⟩ := positive hB hg hgη hη hv
    obtain ⟨r, q, hq, hr, hc, he⟩ := d.tangent hB hu ht hT
    refine ⟨fun _ => r, fun _ => q, fun _ => ⟨hq, ?_⟩, ?_, ?_⟩
    · simpa only [one_mul, target] using hr
    · simpa using hc.trans (hE' u h)
    · rw [d.eZ_actual] at he
      simp only [f, fstar, correction, zero_div, add_zero, Fintype.sum_unique]
      linarith only [he]

/-- Amplitude comparison for centered conditional residuals. The
divergence bounds are the only estimates required on this input law. -/
theorem bound (hB : 0 < B) (hg : 0 < g) (hgη : g ≤ η) (hη : η ≤ 1/32)
    (hE : d.D g (g*B) ≤ E)
    (hE' : ∀ u ∈ Icc (1-2*η) (1-η), d.D (actual B g u) (target B g u) ≤ E') :
    d.f B g 1 ≤ d.fstar B g (1-2*η) + 576*((g+η)*g*E + E') := by
  have he := (d.D_nonneg hg (mul_pos hg hB)).trans hE
  have hl : 1-2*η ∈ Icc (1-2*η) (1-η) := ⟨le_rfl, by linarith⟩
  have h := positive hB hg hgη hη (show 1-2*η ∈ Icc (1-2*η) 1 from ⟨le_rfl, by linarith⟩)
  have he' := (d.D_nonneg h.2.1 h.2.2).trans (hE' _ hl)
  exact EulerPath.single hB hg hgη hη he he' (d.single hB hg hgη hη hE hE')

end Model

end Six.PathFlow
