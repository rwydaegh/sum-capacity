import Six.OutputErrorProjection
import Six.OutputErrorAffine
import Six.OutputErrorTangent

/-! # The amplitude bound under the joint observation law

The two mixture representations can have unrelated conditioning
spaces. The side observations and the latent residual are sampled
on one space. The entropy cost is the actual difference of the
two conditional entropies after whitening.
-/

noncomputable section
namespace Six.OutputError

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real Set
  Comparison Frames PhasePrice FineRotation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B Ξ α β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace Ξ]
    [MeasurableSpace α] [MeasurableSpace β]
    {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d₀ : Planes.Decomposition P Q)
    (w : ℝ) (r : Bool)
    (e : OrthonormalBasis (active d₀ w r) ℝ E)
    (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B Ω) [IsMarkovKernel K]
    (η : Measure β) [IsProbabilityMeasure η] (J : Kernel β α) [IsMarkovKernel J]
    {μ : Measure Ξ} {T : Ξ → B × Ω × E} {W : Ξ → (β × α × E) × E}
    {X R : Ω → E} {Y : α → E} {U H : Ξ → E} {τ δ K₀ : ℝ}
    {v : Reference} {i j : Row} {f : Frame}

local notation "A" => Block (active d₀ w r) (Lp ℝ 2 μ)
local notation "c₀" => cosine d₀ w r
local notation "q" => (1/C v.g v.s)
local notation "p" => (1/d v.g)
local notation "a" => whitening c₀ (postDev τ (d v.g))
local notation "D" => diag e a
local notation "γ" => stdGaussian E

set_option maxHeartbeats 1000000 in
theorem physical_flow (hv : Valid v δ) (ht : 0 < τ) (hk : 0 ≤ K₀)
    (hX : Measurable X) (hi : MemLp X 2 (K ∘ₘ ν))
    (hR : Measurable R) (hj : MemLp R 2 (K ∘ₘ ν))
    (hY : Measurable Y)
    (hT : MeasurePreserving T μ (experiment ν K E))
    (hW : MeasurePreserving W μ ((experiment η J E).prod γ))
    (hU : MemLp U 2 μ) (hH : MemLp H 2 μ)
    (hnoise : ∀ᵐ z ∂μ, (T z).2.2 = (noises τ (d v.g) ((W z).1.2.2,(W z).2)).2)
    (hhigh : ∀ᵐ z ∂μ, H z = U z + √(d v.g) • (W z).2)
    (O N : A)
    (hscore : ‖(√τ)⁻¹ • coord e (pilotField_lp η J hY hW) - q • coord e hU‖^2 ≤ K₀*M v j i)
    (hdiff : ‖N-O‖ ≤ 3*(√f.B+√j.eB))
    (henergy : ‖coord e ((latent_lp ν K hj).comp_measurePreserving hT)‖^2 = i.eB/v.g)
    (h₀ : ⟪linearScore c₀ q p (scale c₀ (coord e hU) + O) N (coord e hH),
      coord e ((latent_lp ν K hj).comp_measurePreserving hT)⟫ = 0)
    (hview : ∀ l ∈ Icc (0:ℝ) 1,
      let L := linearScore c₀ q p (scale c₀ (coord e hU) + O +
        l • coord e ((latent_lp ν K hj).comp_measurePreserving hT)) N (coord e hH)
      let V := view (fun z => X z+l • D (R z)) ∘ T
      Observable e μ V L ∧ ∃ G : (β × E) × E → B × E, Measurable G ∧
        V = fun z => G (view Y (W z).1,(W z).2)) :
    v.a * (2*Smoothed.conditional ν K (fun z => X z + D (R z)) - 2*Smoothed.conditional ν K X)
      ≤ amplitude v f i j (6*((√K₀+3)+2)) (bSq d₀ w) (weight v (bSq d₀ w)) := by
  let Z (l : ℝ) (z) := X z + l • D (R z)
  let F (l : ℝ) := 2*Smoothed.conditional ν K (Z l)
  let R₀ := coord e ((latent_lp ν K hj).comp_measurePreserving hT)
  let S := (√τ)⁻¹ • coord e (pilotField_lp η J hY hW)
  let B₀ := ∫ z, ‖D (R z.2.1)‖^2 ∂experiment ν K E
  have hh : v.a*(F 1-F 0) ≤ amplitude v f i j (6*((√K₀+3)+2)) (bSq d₀ w)
      (weight v (bSq d₀ w)) := by
    refine tangent_flow d₀ w r («D» := B₀) hv hk S (coord e hU) (coord e hH) O N R₀
      henergy hscore hdiff h₀ ?_
    intro l hl
    have hm : Measurable (Z l) := hX.add (((D).measurable.comp hR).const_smul _)
    have hlp : MemLp (Z l) 2 (K ∘ₘ ν) :=
      hi.add ((hj.continuousLinearMap_comp D).const_smul l)
    obtain ⟨ho,G,hG,he⟩ := hview l hl
    obtain ⟨V,hV,hL,hproj⟩ := pilot_projection e c₀ ν K η J ht (d_pos hv.hg)
      hm hY hT hW hU hH hnoise hhigh hG he _ ho
    refine ⟨V,hV,hL,?_⟩
    intro u _ _
    have hu := conditional_tangent e a ν K hm hlp hR hj hT (u-l)
    have heq : (fun z => Z l z + (u-l) • D (R z)) = Z u := by
      funext z
      unfold Z
      rw [sub_smul]
      abel
    rw [heq,← hproj] at hu
    exact hu
  simpa only [F,Z,one_smul,zero_smul,add_zero] using hh

end Six.OutputError
