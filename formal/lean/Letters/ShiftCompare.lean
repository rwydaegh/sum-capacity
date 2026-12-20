import Letters.ShiftLaw
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The finite difference proof of the information bound. -/
noncomputable section
namespace Letters.ShiftLaw
open Set Real Filter
open scoped Topology

/-- Compare the entropy at t and q t. The supremum over t absorbs
the unknown value at q t. The quadratic remainder disappears as q tends to 1. -/
theorem finite_comparison {I : ℝ → ℝ} {M C : ℝ}
    (quad : ∀ t : ℝ, 0 < t → I t ≤ M*t^2)
    (step : ∀ b h : ℝ, 0 < b → 0 < h →
      I (b+h) ≤ I b + h * (I b / b + b * C) + M * h^2) :
    I 1 ≤ C := by
  let S := (fun t : ℝ => I t / t^2) '' Ioi 0
  have one : I 1 ∈ S := ⟨1,mem_Ioi.mpr zero_lt_one,by simp⟩
  have ub : BddAbove S := by
    refine ⟨M,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (div_le_iff₀ (pow_pos (show 0 < t from ht) 2)).mpr (quad t ht)
  refine (le_csSup ub one).trans ?_
  have hq (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
      sSup S ≤ q * C + M * (1-q) := by
    have h : sSup S ≤ q * sSup S + (1-q)*(q*C + M*(1-q)) := by
      apply csSup_le ⟨_,one⟩
      rintro _ ⟨t,ht,rfl⟩
      change 0 < t at ht
      have hp := mul_pos hq ht
      have hu := (div_le_iff₀ (pow_pos hp 2)).mp
        (le_csSup ub (show I (q*t) / (q*t)^2 ∈ S from ⟨q*t,hp,rfl⟩))
      have hs := step (q*t) ((1-q)*t) hp (mul_pos (sub_pos.mpr hq') ht)
      rw [show q*t+(1-q)*t = t by ring] at hs
      apply (div_le_iff₀ (pow_pos ht 2)).mpr
      refine hs.trans ?_
      field_simp
      linarith only [hu]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hq')
    linarith only [h]
  have hlim : Tendsto (fun q : ℝ => q * C + M*(1-q)) (𝓝[<] 1) (𝓝 C) := by
    simpa using (show Continuous (fun q : ℝ => q * C + M*(1-q)) by fun_prop).continuousWithinAt
      (x := 1) (s := Iio 1) |>.tendsto
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with q h h'
  exact hq q h' h

/-- A sufficient threshold for the exponential errors in this step.
It does not specify how large the channel powers have to be. -/
theorem exponential_error {K k : ℕ} (hK : 4194304 ≤ K) (hk : K ≤ 4*k) :
    let e := exp (-(k:ℝ) / 4096)
    e + 6 * √e ≤ 1 / (K:ℝ)^3 := by
  have hp : (4194304:ℝ) ≤ K := by exact_mod_cast hK
  have hq : (K:ℝ) ≤ 4*k := by exact_mod_cast hk
  have ha : (0:ℝ) < K := by linarith
  let u := (K : ℝ) / 4194304
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have hu : u ≤ exp u := by linarith [add_one_le_exp u]
  have hx : 7 * (K:ℝ)^3 ≤ exp ((k:ℝ)/8192) := by
    calc
      _ ≤ (2:ℝ)^80 * u^3 := by
        unfold u
        linarith only [show (0:ℝ) < (K:ℝ)^3 by positivity]
      _ ≤ exp 1 ^ 80 * exp u ^ 3 := by
        have h0 : 0 ≤ u := by unfold u; positivity
        exact mul_le_mul (pow_le_pow_left₀ (by norm_num) he _) (pow_le_pow_left₀ h0 hu _)
          (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
        unfold u
        push_cast
        linarith
  have hy : √(exp (-(k:ℝ)/4096)) = exp (-(k:ℝ)/8192) := by
    apply (Real.sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le).mpr
    rw [sq,← exp_add]
    congr 1
    ring
  dsimp only
  rw [hy]
  calc
    _ ≤ 7 * exp (-(k:ℝ)/8192) := by
      have hh : exp (-(k:ℝ)/4096) ≤ exp (-(k:ℝ)/8192) :=
        exp_le_exp.mpr (by linarith)
      linarith
    _ ≤ _ := by
      rw [neg_div,exp_neg,← div_eq_mul_inv]
      exact (div_le_div_iff₀ (exp_pos _) (by positivity)).mpr (by linarith)

end Letters.ShiftLaw
