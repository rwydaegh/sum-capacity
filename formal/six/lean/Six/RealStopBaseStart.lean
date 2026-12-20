import Six.RealStopBase
import Six.RealStopTransfer
import Six.RealStopStart
import Six.EntranceRealMerge

/-! Initial law on the actual pilot draws. The total heat is g on
each active coordinate and g + θ on each kept coordinate. The extra
pilot sample has disappeared from the distribution of the output. -/

noncomputable section
namespace Six.EntranceReal.Stop

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real
  Comparison Comparison.TwoRows FrameLabel FrameClean Frames
open scoped Classical RealInnerProductSpace

section Heat
variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (i : Bool) (k : Constants) (v : Reference) (b : Heats)
    {δ a : ℝ} (hv : Valid v δ) (m : Smoothing k b)

def initialKept (u : d.Index) :=
  if Frames.tag d w u = (false,false) then v.g*(1-k.θ) else v.g

local notation "S" => RealFlow.extend (assigned d w i) (initialKept d w k v) (variance k v b 1)
local notation "Z" => tags d w i

include hv m in
theorem initial_positive (u : d.Index) : 0 ≤ S u := by
  rw [variance_one]
  refine (RealFlow.extend_pos _ ?_ (fun l => (initial_bounds k v b m hv l).1) u).le
  intro t _
  unfold initialKept
  split
  · exact (initial_bounds k v b m hv false).1
  · exact hv.hg

theorem initial_heats (ha : a^2 = v.g) :
    (fun u => pilotHeat Z a k.θ u + S u) = Kept.heated Z k v := by
  funext u
  rw [variance_one]
  simp only [pilotHeat,masked,Function.comp_apply,ha,RealFlow.extend,assigned,tags,
    initialKept,Kept.heated]
  obtain ⟨p,q,h⟩ : ∃ p q, Frames.tag d w u = (p,q) :=
    ⟨(Frames.tag d w u).1,(Frames.tag d w u).2,rfl⟩
  cases i <;> cases p <;> cases q <;> simp [h,initial] <;> ring

end Heat

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w (!j)} {U : Table t y d w j}
    (D : T.PilotDraw) (F : U.PilotDraw) (b : Heats)
    {δ a : ℝ} (hv : Valid v δ) (m : Smoothing k b)

local notation "A" => T.disclosure.experiment
local notation "B" => U.disclosure.experiment
local notation "I" => active d w (!j)
local notation "q" => Fintype.card (↥(I) ⊕ Fin 0)
local notation "μ" => Measure.prod (Measure.prod T.disclosure.experiment.law U.disclosure.experiment.law) (normal q k.θ)
local notation "E" => FrameLabel.direct d w (!j)
local notation "Z" => tags d w (!j)
local notation "row" => assigned d w (!j)
local notation "S" => RealFlow.extend row (initialKept d w k v) (variance k v b 1)

include hv m in
set_option maxHeartbeats 800000 in
theorem baseWord_start (ha : a^2 = v.g) :
    readingLaw E S μ (baseWord D F a) = startLaw E x y Z k v a := by
  have hp := ((MeasurePreserving.id (x.p.dist.prod y.p.dist)).prod
    (pilotNoise_law E Z a k.θ k.θ_nonneg)).comp (rawPair_law D F)
  have he := readingLaw_pair S E (pilotHeat Z a k.θ)
    (initial_positive d w (!j) k v b hv m) (pilotHeat_nonneg Z a k.θ k.θ_nonneg)
    (measurable_of_finite (fun u : x.I × y.I => x.X u.1 + a • y.X u.2)) (baseWord_meas D F a) hp
    (fun _ => add_assoc _ _ _)
  rw [initial_heats d w (!j) k v b ha] at he
  rw [he,← Pilots.mix_dist]
  rfl

end Six.EntranceReal.Stop
