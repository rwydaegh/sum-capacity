import Six.OutputErrorPosterior
import Six.OutputErrorLinear
import Six.OutputErrorConditional

/-! # The pilot, second reading and whitened path on one space

A latent state contains both words, the earlier pilot, the auxiliary
labels and all readings except the two successive high noises. The
first noise completes the clean pilot. The next one produces the
disclosed high reading.
-/

noncomputable section
namespace Six.OutputError.Reading

open Letters MeasureTheory ProbabilityTheory Real FineRotation
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {E Ω B β ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis ι ℝ E) (c : ι → ℝ)
    (τ d : ℝ) (Y O R : Ω → E) (L : Ω → B)

local notation "D" => (Ω × E) × E
local notation "a" => whitening c (postDev τ d)

def clean (z : D) := Y z.1.1 + √τ • z.1.2

def high (z : D) := clean τ Y z + √d • z.2

def retained (z : Ω × E) := (L z.1,Y z.1 + √(τ+d) • z.2)

def posterior (z : Ω × E) := Y z.1 + (τ/√(τ+d)) • z.2

def center (z : Ω × E) := diag e a (diag e c (posterior τ d Y z) + O z.1)

def curve (l : ℝ) (z : Ω × E) := center e c τ d Y O z + l • diag e a (R z.1)

def written (l : ℝ) (z : D) :=
  ((L z.1.1,high τ d Y z),
    diag e a (diag e c (clean τ Y z) + O z.1.1 + l • R z.1.1))

def recover (O R : β → E) (L : β → B) (l : ℝ) (z : (β × E) × E) :=
  ((L z.1.1,√τ • z.1.2 + √d • z.2),
    diag e a (diag e c (√τ • z.1.2) + O z.1.1 + l • R z.1.1))

variable {τ d}

theorem undo (hc : ∀ i, 0 < c i) (ht : 0 < τ) (hd : 0 < d) (z : E) :
    diag e a (diag e c (postDev τ d • z)) = z := by
  apply e.repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,diag_inner,
    diag_inner,real_inner_smul_right,whitening]
  have := hc i
  have := postDev_pos ht hd
  field_simp

theorem written_eq (hc : ∀ i, 0 < c i) (ht : 0 < τ) (hd : 0 < d)
    (l : ℝ) (z : D) :
    let n := noises τ d (z.1.2,z.2)
    written e c τ d Y O R L l z =
      (retained τ d Y L (z.1.1,n.1),curve e c τ d Y O R l (z.1.1,n.1) + n.2) := by
  let n := noises τ d (z.1.2,z.2)
  have he := after_extra ht hd (Y z.1.1) (z.1.2,z.2)
  have hu : clean τ Y z = posterior τ d Y (z.1.1,n.1) + postDev τ d • n.2 := he.2.1
  have hh : high τ d Y z = Y z.1.1 + √(τ+d) • n.1 := he.1
  change _ = (retained τ d Y L (z.1.1,n.1),curve e c τ d Y O R l (z.1.1,n.1) + n.2)
  unfold written retained curve center
  rw [hh,hu]
  simp only [map_add,map_smul]
  have h := undo e c hc ht hd n.2
  simp only [map_smul] at h
  rw [h]
  congr 1
  abel

theorem written_fine {Y : Ω → E} {C : Ω → β} (O R : β → E) (L : β → B)
    (ht : 0 < τ) (d l : ℝ) (z : D) :
    written e c τ d Y (O ∘ C) (R ∘ C) (L ∘ C) l z =
      recover e c τ d O R L l
        ((C z.1.1,(√τ)⁻¹ • Y z.1.1 + z.1.2),z.2) := by
  have he : √τ • ((√τ)⁻¹ • Y z.1.1 + z.1.2) = clean τ Y z := by
    rw [smul_add,smul_inv_smul₀ (sqrt_pos.mpr ht).ne']
    rfl
  unfold recover
  rw [he]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace β]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]

local notation "γ" => stdGaussian E

theorem center_meas (τ d : ℝ) (hy : Measurable Y) (ho : Measurable O) :
    Measurable (center e c τ d Y O) := by
  unfold center posterior
  fun_prop

theorem retained_meas (τ d : ℝ) (hy : Measurable Y) (hl : Measurable L) :
    Measurable (retained τ d Y L) := by
  unfold retained
  fun_prop

theorem recover_meas (O R : β → E) (L : β → B) (τ d l : ℝ) (ho : Measurable O)
    (hr : Measurable R) (hl : Measurable L) : Measurable (recover e c τ d O R L l) := by
  unfold recover
  fun_prop

theorem center_lp (τ d : ℝ) (hy : MemLp Y 2 ρ) (ho : MemLp O 2 ρ) :
    MemLp (center e c τ d Y O) 2 (ρ.prod γ) := by
  have hz : MemLp (fun z : Ω × E => z.2) 2 (ρ.prod γ) := IsGaussian.memLp_two_id.comp_snd ρ
  have hh : MemLp (posterior τ d Y) 2 (ρ.prod γ) :=
    (hy.comp_fst γ).add (hz.const_smul _)
  exact ((hh.continuousLinearMap_comp (diag e c)).add (ho.comp_fst γ)).continuousLinearMap_comp
    (diag e (whitening c (postDev τ d)))

theorem clean_lp (τ : ℝ) (hy : MemLp Y 2 ρ) :
    MemLp (clean τ Y) 2 ((ρ.prod γ).prod γ) := by
  have hz : MemLp (fun z : Ω × E => z.2) 2 (ρ.prod γ) := IsGaussian.memLp_two_id.comp_snd ρ
  exact ((hy.comp_fst γ).add (hz.const_smul (√τ))).comp_fst γ

theorem high_lp (τ d : ℝ) (hy : MemLp Y 2 ρ) :
    MemLp (high τ d Y) 2 ((ρ.prod γ).prod γ) := by
  have hz : MemLp (fun z : D => z.2) 2 ((ρ.prod γ).prod γ) :=
    IsGaussian.memLp_two_id.comp_snd (ρ.prod γ)
  exact (clean_lp Y ρ τ hy).add (hz.const_smul _)

end Six.OutputError.Reading
