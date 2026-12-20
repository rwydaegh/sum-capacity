import Six.OutputErrorAmplitude
import Six.Innovation

/-! # The prediction and innovation errors in the direct reading -/

noncomputable section
namespace Six.OutputError

open Real Comparison PhasePrice Frames MeasureTheory Letters.Channel

variable {k : Constants} {v : Reference} {f : Frame} {i j : Row} {δ : ℝ}

def directRate (θ K : ℝ) := 6 * (2+4/θ) * (K+4)

theorem direct_bound (hv : Valid v δ) (hθ : 0 < k.θ) (hsmall : 6*√v.g ≤ k.θ)
    {K E Z : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E) (hZ : 0 ≤ Z)
    (hpred : E ≤ K * (1+d v.g) * (M v j i + f.B)) (hinnov : Z ≤ 4*f.B) :
    v.a * direct k v (E+Z) ≤ directRate k.θ K * √(√v.g) * budget v f i j := by
  have hg := hv.hg
  have hB := f.hB
  have hm := M_nonneg (i := j) (j := i) hg
  have hd := d_pos hg
  have hs := (powers hg (gain_le hv)).1
  have h₁ : 2*v.g*(E+Z)/(P0 v.g v.s+v.g) ≤ 2*v.g*(E+Z) :=
    div_le_self (by positivity) (by linarith only [first_power hv,hg])
  have h₂ : 2*v.g*(E+Z)/(k.θ-v.g) ≤ 4/k.θ * (v.g*(E+Z)) := by
    calc
      _ ≤ 2*v.g*(E+Z)/(k.θ/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith only [hs,hsmall,hg])
      _ = _ := by ring
  have hh : direct k v (E+Z) ≤ (2+4/k.θ)*(v.g*(E+Z)) := by
    unfold direct
    linarith only [h₁,h₂]
  have he : E+Z ≤ (K+4)*(1+d v.g)*(M v j i + f.B) := by
    linarith only [hpred,hinnov,hm,mul_nonneg hd.le (add_nonneg hm hB)]
  have he' : v.g * (M v j i + f.B) ≤ budget v f i j := by
    unfold budget
    linarith only [M_nonneg (i := i) (j := j) hg,
      mul_le_of_le_one_left hm (gain_le hv)]
  obtain ⟨_,ha,ha',_⟩ := weight_bounds v hv
  calc
    _ ≤ 3*v.g * ((2+4/k.θ)*(v.g*((K+4)*(1+d v.g)*(M v j i+f.B)))) :=
      (mul_le_mul_of_nonneg_left hh ha).trans
        (mul_le_mul ha' (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hg.le)
          (by positivity)) (by positivity) (by positivity))
    _ = 3*(2+4/k.θ)*(K+4) * ((v.g*(1+d v.g)) * (v.g*(M v j i+f.B))) := by ring
    _ ≤ 3*(2+4/k.θ)*(K+4) * ((2*√(√v.g)) * budget v f i j) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (d_bounds hg (gain_le hv)).2.2 he' (by positivity) (by positivity))
        (by positivity)
    _ = _ := by unfold directRate; ring

section Physical

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (a : Planes.Decomposition P Q)
    (w : ℝ) (r : Bool)

local notation "I" => active a w r

def sine (l : I) := Frames.s l.val.val

theorem sine_sum : ∑ l : I, (sine a w r l)^2 = B a w := by
  rw [B_eq a w r]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro l _ hl
  have hn : paired w l.val.val ≠ true :=
    fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  by_contra hl
  · have hh := (Finset.mem_filter.mp l.property).2
    rcases Bool.or_eq_true_iff.mp hh with hl' | hp
    · generalize l.val.val = b at hl' hl
      cases b with
      | line => simp [Frames.s] at hl
      | plane => simp [lineType] at hl'
    · exact hn hp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis (active a w r) ℝ E)

/-- The partner cost is the actual Gaussian integral, including the
identity coupling on unpaired axes. -/
def innovation (k : Constants) (v : Reference) : ℝ :=
  ∑ l : I, 2 * (1 - 1 / √(1 + Innovation.q k.θ (d v.g) (sine a w r l)))

theorem innovation_eq (hv : Valid v δ) (hθ : 0 < k.θ) (hθ' : k.θ ≤ 1/2) :
    (∫ z : Innovation.Raw E, ‖z.1 - Innovation.noise e (sine a w r) k.θ (d v.g) z‖^2 ∂Innovation.law E)
      = innovation a w r k v :=
  Innovation.cost_eq e (sine a w r) hθ (by linarith only [hθ']) (d_pos hv.hg)

include e in
theorem innovation_bound (hv : Valid v δ) (hθ : 0 < k.θ) (hθ' : k.θ ≤ 1/2) :
    0 ≤ innovation a w r k v ∧ innovation a w r k v ≤ 4*B a w := by
  rw [← innovation_eq a w r e hv hθ hθ']
  refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  have hh : k.θ/(1-k.θ) ≤ 1 :=
    (div_le_iff₀ (by linarith only [hθ'] : 0 < 1-k.θ)).mpr (by linarith only [hθ'])
  have hd := (d_bounds hv.hg (gain_le hv)).2.1.trans (powers hv.hg (gain_le hv)).2.2
  have hc := Innovation.cost_le e (sine a w r) hθ
    (by linarith only [hθ'] : k.θ < 1) (d_pos hv.hg)
  rw [sine_sum] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (by linarith only [hh,hd]) (B_nonneg a w))

end Physical

end Six.OutputError
