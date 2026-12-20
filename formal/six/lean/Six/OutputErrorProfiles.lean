import Six.OutputErrorTransfer
import Six.OutputErrorSplit

/-! # Coupling the actual pilot profiles to the two scalar heats

The tag is sampled before either high noise. Its value agrees
pointwise in the common coupling. The old and new side labels are
recovered from the split observations by rescaling the high block.
-/

noncomputable section
namespace Six.OutputError.Pilot

open Letters Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Real
  FrameLabel FineRotation LowAxes Six.OutputError.Gaussian
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

variable {Ω ι κ α : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {n : ℕ}
    [Fintype κ] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {m : ℕ} (e : OrthonormalBasis ι ℝ (Space n)) (S : Finset ι)
    (b : OrthonormalBasis κ ℝ (Space m))
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {X : Ω → Space n} {T : Ω → α} {Y : α → Space m} {τ d w M : ℝ}

local notation "E" => Space n
local notation "U" => Space (Fintype.card (Sᶜ : Finset ι))
local notation "V" => Space (Fintype.card S)
local notation "γ" => stdGaussian E
local notation "η" => stdGaussian U
local notation "δ" => stdGaussian V
local notation "μ" => ρ.prod (normal n τ)
local notation "ν" => Measure.prod (ρ.prod η) δ

def profile (X : Ω → Space n) (T : Ω → α) (Y : α → Space m) (τ t w : ℝ) :=
  disclosureInfo ν b (pilotAt e S X τ t) (fun z => T z.1.1) Y w

theorem pilotAt_meas (hx : Measurable X) (τ t : ℝ) : Measurable (pilotAt e S X τ t) := by
  unfold pilotAt loData hiData
  fun_prop

theorem clean_profile (hx : Measurable X) (ht : Measurable T) (hy : Measurable Y)
    (hm : ∀ i, ‖Y i‖ ≤ M) (hτ : 0 < τ) (hw : 0 < w) :
    disclosureInfo μ b (combined X) (T ∘ Prod.fst) Y w =
      profile e S b ρ X T Y τ τ w := by
  have hc : Measurable (combined X) := (hx.comp measurable_fst).add measurable_snd
  exact profile_transfer b hc (ht.comp measurable_fst) (pilotAt_meas e S hx τ τ)
    (ht.comp measurable_fst.fst) hy hm (scale_sample_law ρ τ) (separate_law e S ρ)
    (normalized_meas e S τ) (unscale_meas e S τ) (clean_eq e S X hτ)
    (unscale_eq e S hτ) (fun _ => rfl) hw

theorem later_profile (hx : Measurable X) (ht : Measurable T) (hy : Measurable Y)
    (hm : ∀ i, ‖Y i‖ ≤ M) (hτ : 0 < τ) (hd : 0 < d) (hw : 0 < w) :
    disclosureInfo ((μ).prod γ) b (later e S X d) (fun z => T z.1.1) Y w =
      profile e S b ρ X T Y τ (τ+d) w := by
  have hc : Measurable (later e S X d) := by unfold later combined; fun_prop
  exact profile_transfer b hc (ht.comp measurable_fst.fst) (pilotAt_meas e S hx τ (τ+d))
    (ht.comp measurable_fst.fst) hy hm ((scale_sample_law ρ τ).prod (MeasurePreserving.id γ))
    (later_law e S ρ hτ hd) (normalized_meas e S (τ+d)) (unscale_meas e S (τ+d))
    (later_eq e S X τ d) (unscale_eq e S (add_pos hτ hd)) (fun _ => rfl) hw

end Six.OutputError.Pilot
