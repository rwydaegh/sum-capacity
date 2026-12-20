import Six.OutputErrorSeed
import Six.HotAugment

/-! # The two fresh high noises in the original message sample -/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Smoothed Real
  PilotCharge Comparison OutputSecond.Canonical
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {n b : ℕ} (y : Word n) (k : Constants) (G : Design y) (s : Labels y k G)
    {v : Reference} {i j : Row} (h : PilotCharge.Record y k G s v i j)
    (S : Finset (Fin G.dimK)) (R : Space (Fintype.card S) ≃ₗᵢ[ℝ] Space b)

local notation "A" => Space G.dimV
local notation "E" => Space G.dimK
local notation "B" => Space b
local notation "η" => stdGaussian A
local notation "γ" => stdGaussian B
local notation "e" => EuclideanSpace.basisFun (Fin G.dimK) ℝ
local notation "J" => FrameLabel.project e S
local notation "p" => lifted y k G s h S b
local notation "μ" => extendedLaw y G S b
local notation "T" => first y k G S R
local notation "Z" => privateNoise y G S b
local notation "Y" => message y G S b

def primeValue (i : y.I) := R (J (G.pilot (y.X i)))

def rawNoise (z : Seed y G S) := R (J z.1.1.2.1)

theorem early_noise :
    MeasurePreserving (fun z => ((seedCode y G S z,rawNoise y G S R z),z.2))
      (seedLaw y G S) ((y.p.dist.prod γ).prod η) := by
  let V := Space (Fintype.card S)
  have he : MeasurePreserving R (stdGaussian V) γ :=
    ⟨R.continuous.measurable,stdGaussian_map _⟩
  have ht : MeasurePreserving (fun z : E => R (J z)) (stdGaussian E) γ :=
    he.comp (measurePreserving_snd.comp (LowAxes.standard e S))
  have hm : MeasurePreserving (fun z : y.I × E × unitInterval => (z.1,R (J z.2.1)))
      (wordSeed y G) (y.p.dist.prod γ) :=
    (MeasurePreserving.id y.p.dist).prod (ht.comp measurePreserving_fst)
  exact (hm.comp measurePreserving_fst).prod (MeasurePreserving.id η)

private theorem add_noise (b : ℕ) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    MeasurePreserving (fun z : Space b × Space b => √u • z.1 + √t • z.2)
      ((stdGaussian (Space b)).prod (stdGaussian (Space b))) (normal b (u+t)) := by
  have hn (r : ℝ) : MeasurePreserving (fun z => √r • z) (stdGaussian (Space b)) (normal b r) :=
    ⟨measurable_id.const_smul (√r),rfl⟩
  exact (HotAugment.normal_add b hu ht).comp ((hn u).prod (hn t))

local notation "ν" => seedLaw y G S

def firstNoise (z : Seed y G S × B) := √k.θ • rawNoise y G S R z.1 + √(1-k.θ) • z.2

theorem first_noise :
    MeasurePreserving (fun z => ((seedCode y G S z.1,firstNoise y k G S R z),z.1.2))
      ((ν).prod γ) ((y.p.dist.prod γ).prod η) := by
  have hn := add_noise b k.θ_nonneg (sub_nonneg.mpr k.θ_le)
  rw [add_sub_cancel] at hn
  have he : normal b 1 = γ := by
    simp [normal,show (fun z : Space b => z) = id from rfl]
  rw [he] at hn
  have hp := ((MeasurePreserving.id y.p.dist).prod hn).comp
    (measurePreserving_prodAssoc y.p.dist γ γ)
  exact (hp.prod (MeasurePreserving.id η)).comp
    ((flip_law (y.p.dist.prod γ) η γ).comp
      ((early_noise y G S R).prod (MeasurePreserving.id γ)))

theorem first_noise_eq (hθ : 0 < k.θ) (z : Extended y G S b) :
    T (p z) - primeValue y G S R (Y z) = firstNoise y k G S R z.1 := by
  change R (J (√k.θ • ((√k.θ)⁻¹ • G.pilot (y.X (Y z)) + z.1.1.1.1.2.1))) +
    √(1-k.θ) • z.1.2 - R (J (G.pilot (y.X (Y z)))) = _
  rw [smul_add,smul_inv_smul₀ (sqrt_pos.mpr hθ).ne',map_add,map_add,map_smul,map_smul,
    add_assoc,add_sub_cancel_left]
  rfl

theorem seed_first (hθ : 0 < k.θ) :
    MeasurePreserving (fun z => (Y z,T (p z) - R (J (G.pilot (y.X (Y z)))),Z (p z)))
      μ (y.p.dist.prod ((γ).prod η)) := by
  change MeasurePreserving (fun z => (Y z,T (p z) - primeValue y G S R (Y z),Z (p z))) _ _
  simp_rw [first_noise_eq y k G s h S R hθ]
  exact (measurePreserving_prodAssoc y.p.dist γ η).comp
    ((first_noise y k G S R).comp measurePreserving_fst)

theorem seed_high (hθ : 0 < k.θ) {D : ℝ} (hd : 0 ≤ D) :
    MeasurePreserving (fun z => high y k G S R D (p z) - primeValue y G S R (Y z)) μ
      (normal b (1+D)) := by
  have hm : MeasurePreserving (firstNoise y k G S R) ((ν).prod γ) γ :=
    measurePreserving_snd.comp (measurePreserving_fst.comp (first_noise y k G S R))
  have hn := add_noise b zero_le_one hd
  simp only [sqrt_one,one_smul] at hn
  have he (z) : high y k G S R D (p z) - primeValue y G S R (Y z) =
      firstNoise y k G S R z.1 + √D • z.2 := by
    rw [high,add_sub_right_comm,first_noise_eq y k G s h S R hθ]
    rfl
  simp_rw [he]
  exact hn.comp (hm.prod (MeasurePreserving.id γ))

end Six.OutputError.Pilot
