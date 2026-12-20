import Six.OutputErrorData
import Six.OutputErrorPhysical
import Six.OutputErrorVisible
import Six.OutputErrorSamples
import Six.OutputErrorAxis

/-! # The amplitude estimate for two successive noisy pilot readings

The state ω contains all observations made before the last two high
noises. The finer data C include the first sender and the second
sender's private reading. The retained side data use only a function
of C and the new high reading. The construction supplies both score
laws and the observable linear correction on that sample.
-/

noncomputable section
namespace Six.OutputError.Reading

open Letters Letters.Channel MeasureTheory ProbabilityTheory Real Set
  Comparison Frames PhasePrice FineRotation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace B] [MeasurableSpace β]
    {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d₀ : Planes.Decomposition P Q)
    (w : ℝ) (r : Bool)
    (e : OrthonormalBasis (active d₀ w r) ℝ E)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (Y : Ω → E) (W : Ω → β) (O R : β → E) (L : β → B) (N : B → E)
    {τ δ K₀ : ℝ} {v : Reference} {i j : Row} {f : Frame}

local notation "c₀" => cosine d₀ w r
local notation "q" => (1/C v.g v.s)
local notation "p" => (1/d v.g)
local notation "dd" => d v.g
local notation "a" => whitening c₀ (postDev τ dd)
local notation "γ" => stdGaussian E
local notation "D" => (Ω × E) × E
local notation "μ" => Measure.prod (ρ.prod γ) γ
local notation "L₀" => retained τ dd Y (L ∘ W)
local notation "ν" => Measure.map L₀ (ρ.prod γ)
local notation "J" => condDistrib id W ρ
local notation "K" => condDistrib id L₀ (ρ.prod γ)
local notation "T" => coarseSample L₀ τ dd
local notation "X" => center e c₀ τ dd Y (O ∘ W)
local notation "R₀" => ((R ∘ W) ∘ (@Prod.fst Ω E))
local notation "O₁" => ((O ∘ W) ∘ (@Prod.fst Ω E) ∘ (@Prod.fst (Ω × E) E))
local notation "N₁" => ((N ∘ L ∘ W) ∘ (@Prod.fst Ω E) ∘ (@Prod.fst (Ω × E) E))
local notation "R₁" => ((R ∘ W) ∘ (@Prod.fst Ω E) ∘ (@Prod.fst (Ω × E) E))

def measuredScore (τ q₀ : ℝ) :=
  ∫ z : D, ‖(√τ)⁻¹ • pilotField J (fun x => (√τ)⁻¹ • Y x) (fineSample W) z -
    q₀ • clean τ Y z‖^2 ∂μ

def increment (τ d : ℝ) :=
  let m := retained τ d Y (L ∘ W)
  let k := condDistrib id m (ρ.prod γ)
  let h (l : ℝ) := 2*Smoothed.conditional ((ρ.prod γ).map m) k
    (curve e c₀ τ d Y (O ∘ W) (R ∘ W) l)
  h 1 - h 0

set_option maxHeartbeats 550000 in
theorem generated (hv : Valid v δ) (ht : 0 < τ) (hk : 0 ≤ K₀)
    (hy : Measurable Y) (hw : Measurable W) (ho : Measurable O) (hr : Measurable R)
    (hl : Measurable L) (hn : Measurable N)
    (hY : MemLp Y 2 ρ) (hO : MemLp (O ∘ W) 2 ρ) (hR : MemLp (R ∘ W) 2 ρ)
    (hN : MemLp (N ∘ L ∘ W) 2 ρ)
    (hscore : measuredScore ρ Y W τ q ≤ K₀*M v j i)
    (hdiff : (∫ z, ‖N (L (W z))-O (W z)‖^2 ∂ρ) ≤ (3*(√f.B+√j.eB))^2)
    (henergy : (∫ z, ‖R (W z)‖^2 ∂ρ) = i.eB/v.g)
    (hi : IndepFun (linearField e c₀ q p (clean τ Y) O₁ N₁ (high τ dd Y)) R₁ μ)
    (hzero : (∫ z, R (W z) ∂ρ) = 0) :
    v.a * increment d₀ w r e ρ Y W O R L τ dd ≤
      amplitude v f i j (6*((√K₀+3)+2)) (bSq d₀ w) (weight v (bSq d₀ w)) := by
  have hd := d_pos hv.hg
  have hL : Measurable L₀ := retained_meas Y _ τ dd hy (hl.comp hw)
  have := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure ρ)
  have := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure (ρ.prod γ))
  have hT := coarse_preserves e ρ hL ht hd
  have hW := fine_preserves (E := E) ρ hw
  have hx : Measurable X := center_meas e c₀ Y _ τ dd hy (ho.comp hw)
  have hX : MemLp X 2 (K ∘ₘ ν) :=
    latent_state (ρ.prod γ) hL (center_lp e c₀ Y _ ρ τ dd hY hO)
  have hj : MemLp R₀ 2 (K ∘ₘ ν) := latent_state (ρ.prod γ) hL (hR.comp_fst γ)
  have hu := clean_lp Y ρ τ hY
  have hh := high_lp Y ρ τ dd hY
  have h₁ : MemLp O₁ 2 μ := (hO.comp_fst γ).comp_fst γ
  have h₂ : MemLp N₁ 2 μ := (hN.comp_fst γ).comp_fst γ
  have h₃ : MemLp R₁ 2 μ := (hR.comp_fst γ).comp_fst γ
  have hs : Measurable (fun x => (√τ)⁻¹ • Y x) := hy.const_smul (√τ)⁻¹
  have hs' := pilotField_lp (ρ.map W) J hs hW
  have h₄ : ‖(√τ)⁻¹ • coord e hs' - q • coord e hu‖^2 ≤ K₀*M v j i := by
    rw [← coord_smul e hs',← coord_smul e hu,← coord_sub e (hs'.const_smul (√τ)⁻¹)
      (hu.const_smul q),coord_energy]
    exact hscore
  have h₅ : ‖coord e h₂-coord e h₁‖ ≤ 3*(√f.B+√j.eB) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← coord_sub e h₂ h₁,coord_energy]
    change (∫ z, ‖N (L (W z.1.1))-O (W z.1.1)‖^2 ∂μ) ≤ _
    rw [integral_fun_fst (fun z : Ω × E => ‖N (L (W z.1))-O (W z.1)‖^2),
      integral_fun_fst (fun z => ‖N (L (W z))-O (W z)‖^2),probReal_univ,one_smul,one_smul]
    exact hdiff
  have h₆ : ‖coord e h₃‖^2 = i.eB/v.g := by
    rw [coord_energy]
    change (∫ z, ‖R (W z.1.1)‖^2 ∂μ) = _
    rw [integral_fun_fst (fun z : Ω × E => ‖R (W z.1)‖^2),
      integral_fun_fst (fun z => ‖R (W z)‖^2),probReal_univ,one_smul,one_smul]
    exact henergy
  have h₇ : (∫ z, R₁ z ∂μ) = 0 := by
    change (∫ z, R (W z.1.1) ∂μ) = 0
    rw [integral_fun_fst (fun z : Ω × E => R (W z.1)),
      integral_fun_fst (fun z => R (W z)),hzero,smul_zero,smul_zero]
  have h₈ := initial_zero e c₀ q p hu h₁ h₂ hh h₃ hi h₇
  have hz : Measurable R₀ := (hr.comp hw).comp measurable_fst
  have hcurve₁ : curve e c₀ τ dd Y (O ∘ W) (R ∘ W) 1 =
      (fun z => X z + diag e a (R₀ z)) := by
    funext z
    rw [curve,one_smul]
    rfl
  have hcurve₀ : curve e c₀ τ dd Y (O ∘ W) (R ∘ W) 0 = X := by
    funext z
    rw [curve,zero_smul,add_zero]
  dsimp only [increment]
  rw [hcurve₁,hcurve₀]
  refine physical_flow d₀ w r e ν K (ρ.map W) J (i := i) (j := j) (f := f)
    («X» := X) (R := R₀) (Y := fun x => (√τ)⁻¹ • Y x) (U := clean τ Y)
    (H := high τ dd Y) («T» := T) (W := fineSample W) («μ» := μ)
    hv ht hk hx hX hz hj hs hT hW hu hh (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
    (coord e h₁) (coord e h₂) h₄ h₅ ?_ ?_ ?_
  · exact h₆
  · exact h₈
  ·   intro l _
      have hview : view (curve e c₀ τ dd Y (O ∘ W) (R ∘ W) l) ∘ T =
          written e c₀ τ dd Y (O ∘ W) (R ∘ W) (L ∘ W) l :=
        funext fun z => (written_eq e c₀ Y _ _ _ (cosine_pos d₀ w r) ht hd l z).symm
      have ha (u) : a u ≠ 0 := by
        unfold whitening
        exact (mul_pos (inv_pos.mpr (cosine_pos d₀ w r u))
          (inv_pos.mpr (postDev_pos ht hd))).ne'
      refine ⟨?_,recover e c₀ τ dd O R L l,recover_meas e c₀ O R L τ dd l ho hr hl,?_⟩
      · have ho' := correction_visible e c₀ a l p q ha hu hh h₁ h₂ h₃
          (W := written e c₀ τ dd Y (O ∘ W) (R ∘ W) (L ∘ W) l) hn
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        rw [← hview] at ho'
        exact ho'
      · exact hview.trans (funext fun z => written_fine e c₀ (Y := Y) (C := W) O R L ht dd l z)

end Six.OutputError.Reading
