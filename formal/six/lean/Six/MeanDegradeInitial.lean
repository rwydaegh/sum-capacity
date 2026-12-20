import Six.MeanDegradeFinite
import Six.SyncJoinDecouple

/-! Initial pilot readings in the comparison. The first and last
pilot components here are taken before adding the independent observation
noises of the opposite sender. All dependence with the high signal is
allowed. The last fresh noise on that signal has variance d. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel GaussianInputs
  Real FrameBridge Frames Comparison PhasePrice
open scoped ENNReal

variable {n l r : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (b : Heats)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Space (count d w j)) (L : Ω → Space l) (Y : Ω → Space r)

local notation "a" => count d w j
local notation "G" => normal r b.d
local notation "ν" => μ.prod G
local notation "t" => v.g*(1-k.θ)
local notation "W" => SyncJoin.side Y
local notation "U" => L ∘ (Prod.fst : Ω × Space r → Ω)
local notation "B" => (A ∘ (Prod.fst : Ω × Space r → Ω))

def initialLaw :=
  extend ((ν).prod (normal l t)) (fun z => ((U) z.1 + z.2, W z.1)) ((B) ∘ Prod.fst) v.g

def initialRef (l : ℕ) :=
  (normal l (KL v.g v.p + k.θ)).prod ((ν).map W)

def initial (o : Observation) :=
  startReading d w j k v b (initialLaw d w j k v b μ A L Y) (initialRef k v b μ Y l)
    (SyncJoin.H μ (SyncJoin.units (fun _ => b.d) Y) + ∑ _ : Fin r, log b.d) o

theorem initial_start {δ : ℝ} (hv : Valid v δ) (hfresh : k.θ < 1)
    (f : Frame) (hf : f.B = Frames.B d w)
    (ha : Measurable A) (hl : Measurable L) (hy : Measurable Y)
    (hA : MemLp A 2 μ) (hL : MemLp L 2 μ) (o : Observation) :
    Start k v f (initial d w j k v b μ A L Y o) := by
  let ρ := (ν).map W
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (SyncJoin.side_meas hy).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (initialRef k v b μ Y l) :=
    inferInstanceAs (IsProbabilityMeasure ((normal l (KL v.g v.p + k.θ)).prod ρ))
  have ht := mul_pos hv.hg (sub_pos.mpr hfresh)
  have hc : 0 < KL v.g v.p + k.θ :=
    add_pos_of_pos_of_nonneg (add_pos hv.hp (mul_pos hv.hg (add_pos one_pos hv.hp))) k.θ_nonneg
  have hw := SyncJoin.side_meas hy
  have hu : Measurable (U) := hl.comp measurable_fst
  have hz := extend_meas hw hu
  have hb : Measurable ((B) ∘ (Prod.fst : (Ω × Space r) × Space l → Ω × Space r)) :=
    (ha.comp measurable_fst).comp measurable_fst
  have hi := (hA.comp_fst G).comp_fst (normal l t)
  have hk := extend_finite ν ρ hw hu (hL.comp_fst G) ht hc
    (by change klDiv ρ ρ ≠ ∞; rw [klDiv_self]; exact ENNReal.zero_ne_top)
  let : IsProbabilityMeasure (initialLaw d w j k v b μ A L Y) :=
    extend_probability _ hz hb _
  exact start d w j k v b (initialLaw d w j k v b μ A L Y) (initialRef k v b μ Y l) _ hv f hf (extend_moment _ hz hb hi v.g).norm.integrable_sq
    (extend_finite _ (initialRef k v b μ Y l) hz hb hi hv.hg (old_pos k v hv) hk) o

end Six.MeanDegrade
