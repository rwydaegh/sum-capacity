import Six.OutputErrorObserve
import Six.OutputErrorLinear
import Six.OutputErrorReference
import Six.OutputErrorMoments

/-! # Testing the relative score in physical variance units

Multiplying the relative score by the reference variance gives a
simple noise-minus-input expression in every observable pairing.
-/

noncomputable section
namespace Six.OutputError

open Letters MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] (e : OrthonormalBasis ι ℝ E)
    (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B Ω) [IsMarkovKernel K]
    {X : Ω → E} {p t : ℝ} (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν))

local notation "P" => experiment ν K E
local notation "D" => B × Ω × E

def displayed (K : Kernel B Ω) (X : Ω → E) (p t : ℝ) (z : B × E) :=
  ((p+t)*inverseDev t) • mixed K (fun x => inverseDev t • X x) z - √t • z.2

def raw (K : Kernel B Ω) (X : Ω → E) (p t : ℝ) :=
  displayed K X p t ∘ view (fun x => inverseDev t • X x)

def proxy (X : Ω → E) (p t : ℝ) (z : B × Ω × E) :=
  (p*inverseDev t) • z.2.2 - X z.2.1

theorem displayed_meas (hX : Measurable X) (p t : ℝ) :
    Measurable (displayed K X p t) :=
  ((mixed_meas K (fun x => inverseDev t • X x) (hX.const_smul _)).const_smul
    ((p+t)*inverseDev t)).sub (measurable_snd.const_smul (√t))

theorem raw_lp (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν)) (p t : ℝ) :
    MemLp (raw K X p t) 2 P :=
  ((mixed_lp ν K (fun x => inverseDev t • X x) (hX.const_smul _)).const_smul
    ((p+t)*inverseDev t)).sub
    ((((latent_lp ν K hi).const_smul (inverseDev t)).add (noise_lp ν K)).const_smul (√t))

theorem proxy_lp (hi : MemLp X 2 (K ∘ₘ ν)) (p t : ℝ) :
    MemLp (proxy X p t) 2 P :=
  ((noise_lp ν K).const_smul (p*inverseDev t)).sub (latent_lp ν K hi)

theorem raw_energy (hp : 0 ≤ p) (ht : 0 < t) :
    (∫ z, ‖raw K X p t z‖^2 ∂P) =
      let S := coord e (mixed_lp ν K (fun x => inverseDev t • X x) (hX.const_smul _))
      (p+t)^2 * ‖relativeScore p t S (coord e (latent_lp ν K hi)) (coord e (noise_lp ν K))‖^2 := by
  let c := (p+t)*inverseDev t
  have ha := mixed_lp ν K (fun x => inverseDev t • X x) (hX.const_smul (inverseDev t))
  have hb := latent_lp ν K hi
  have hn := noise_lp (E := E) ν K
  have hy := (hb.const_smul (inverseDev t)).add hn
  have he : coord e (raw_lp ν K hX hi p t) =
      (p+t) • relativeScore p t (coord e ha) (coord e hb) (coord e hn) := by
    change coord e ((ha.const_smul c).sub (hy.const_smul (√t))) = _
    rw [coord_sub e (ha.const_smul c) (hy.const_smul (√t)),coord_smul e ha,coord_smul e hy,
      coord_add e (hb.const_smul (inverseDev t)) hn,coord_smul e hb,relativeScore,
      smul_sub,smul_smul,smul_smul,show (p+t)*(√t/(p+t)) = √t by field_simp]
  rw [← coord_energy e (raw_lp ν K hX hi p t),he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

variable {Ξ C : Type} [MeasurableSpace Ξ] [MeasurableSpace C] {μ : Measure Ξ}
    {V : Ξ → C} {S N A : Ξ → E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem proxy_test (h : Tests μ V S N) (hs : MemLp S 2 μ) (hn : MemLp N 2 μ)
    (ha : MemLp A 2 μ) (p : ℝ) (ht : 0 < t) :
    Tests μ V (fun z => ((p+t)*inverseDev t) • S z - √t • (inverseDev t • A z + N z))
      (fun z => (p*inverseDev t) • N z - A z) := by
  intro G hG hg
  have hh (z) :
      (p*inverseDev t) • N z - A z = ((p+t)*inverseDev t) • N z -
        √t • (inverseDev t • A z + N z) := by
    have hu : √t*inverseDev t = 1 := mul_inv_cancel₀ (sqrt_pos.mpr ht).ne'
    have hv : t*inverseDev t = √t := by
      nth_rw 1 [← sq_sqrt ht.le]
      rw [sq,mul_assoc,hu,mul_one]
    rw [smul_add,smul_smul,hu,one_smul,add_mul,hv,add_smul]
    abel
  simp only [hh,inner_sub_left,real_inner_smul_left]
  have hN : MemLp (fun z => inverseDev t • A z + N z) 2 μ := (ha.const_smul _).add hn
  have hi' := (Heat.pair_int hN hg).const_mul (√t)
  rw [integral_sub ((Heat.pair_int hs hg).const_mul _) hi',
    integral_sub ((Heat.pair_int hn hg).const_mul _) hi']
  simp only [integral_const_mul,h G hG hg]

end Six.OutputError
