import Six.OutputErrorCoordinates
import Six.OutputErrorProject

/-! # Scaling and adding coordinate fields

These identities convert pointwise equations for the pilot and the
second observation to identities of random vectors in the frame.
-/

noncomputable section
namespace Six.OutputError

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E Ω ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (e : OrthonormalBasis ι ℝ E) {X Y : Ω → E}

theorem coord_add (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    coord e (hX.add hY) = coord e hX + coord e hY := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  rw [PiLp.add_apply]
  filter_upwards [coord_ae e (hX.add hY) i,Lp.coeFn_add (coord e hX i) (coord e hY i),
    coord_ae e hX i,coord_ae e hY i] with w hz hs hx hy
  rw [hz,hs,Pi.add_apply,Pi.add_apply,hx,hy,inner_add_right]

theorem coord_smul (hX : MemLp X 2 μ) (r : ℝ) :
    coord e (hX.const_smul r) = r • coord e hX := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  rw [PiLp.smul_apply]
  filter_upwards [coord_ae e (hX.const_smul r) i,
    Lp.coeFn_smul r (coord e hX i),coord_ae e hX i] with w hz hs hx
  simp only [hz,hs,Pi.smul_apply,hx,smul_eq_mul,real_inner_smul_right]

theorem coord_congr (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (h : X =ᵐ[μ] Y) :
    coord e hX = coord e hY := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [coord_ae e hX i,coord_ae e hY i,h] with w hx hy hw
  rw [hx,hy,hw]

local notation "A" => Block ι (Lp ℝ 2 μ)

def whitening (c : ι → ℝ) (r : ℝ) (i : ι) := (c i)⁻¹ * r⁻¹

def extraTerm (c : ι → ℝ) (p : ℝ) (U H : A) :=
  scale (fun i => (c i)⁻¹) (p • (U-H))

theorem split_score (c : ι → ℝ) (r p : ℝ) (S U H : A) :
    fullScore c p (r⁻¹ • S) U H = scale (whitening c r) S + extraTerm c p U H := by
  apply PiLp.ext
  intro i
  simp only [fullScore,extraTerm,scale_apply,PiLp.add_apply,PiLp.smul_apply,
    smul_add,smul_smul,whitening]

theorem combine_noise {F Z U H : Ω → E} (c : ι → ℝ) (r t p : ℝ)
    (hF : MemLp F 2 μ) (hZ : MemLp Z 2 μ) (hU : MemLp U 2 μ) (hH : MemLp H 2 μ)
    (h : ∀ᵐ z ∂μ, t⁻¹ • Z z = r⁻¹ • F z + p • (U z-H z)) :
    scale (whitening c r) (coord e hF) + extraTerm c p (coord e hU) (coord e hH) =
      scale (whitening c t) (coord e hZ) := by
  have he := coord_congr e (hZ.const_smul t⁻¹)
    ((hF.const_smul r⁻¹).add ((hU.sub hH).const_smul p)) h
  rw [coord_add e (hF.const_smul r⁻¹) ((hU.sub hH).const_smul p),
    coord_smul e hZ,coord_smul e hF,coord_smul e (hU.sub hH),coord_sub e hU hH] at he
  rw [← split_score,fullScore,← he]
  apply PiLp.ext
  intro i
  simp only [whitening,scale_apply,PiLp.smul_apply,smul_smul]

end Six.OutputError
