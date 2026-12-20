import Six.OutputSecondRemove
import Six.OutputSecondCross
import Six.OutputSecondFrame
import Six.OutputErrorRows

/-! The second output after the low replacement and the cancellation
of the interfering clean reading. The remaining comparison concerns
only the high coordinates retained with the independent low pilot. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel PilotCharge FrameLabel FramePilotRef Comparison Real Finset
  Frames FrameCov FrameClean TerminalRows PhasePrice MeasureTheory
open scoped Classical ENNReal

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w (!j)) (U : Table t y d w j) (a : ℝ) {δ : ℝ}

local notation "F" => design d w j y v
local notation "axes" => terminalAxes y F
local notation "L" => lowSet y d w j v
local notation "τ" => lowCost y d w j v
local notation "ref" => powerAt y d w j v (FramePilotRef.power d w j v)
local notation "Q₀" => terminalQ y F ref

def remainder (x y : Word n) (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool)
    (k : Constants) (v : Reference) (a : ℝ) :=
  let e := terminalAxes y (design d w j y v)
  let A := lowSet y d w j v
  highH x y e A a v.g - 2 * (pilotKL x y e A a v.p k.θ).toReal

theorem remove_low (x y : Word n) (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool)
    (k : Constants) (v : Reference) (a : ℝ) (ha : a^2 = v.g) (hv : Valid v δ)
    (hβα : v.β ≤ v.α) (hs : 6*√v.g ≤ k.θ) :
    pilotKL x y (terminalAxes y (design d w j y v)) (lowSet y d w j v) a v.p k.θ ≠ ∞ ∧
    (x.join y a).H v.g ≤ lowRef x y d w j v + remainder x y d w j k v a +
      v.g*CL v.p*lowCost y d w j v/(k.θ-v.g*CL v.p) := by
  let G := design d w j y v
  let e := terminalAxes y G
  let A := lowSet y d w j v
  let R := powerAt y d w j v (FramePilotRef.power d w j v)
  have hq : 0 < CL v.p := add_pos one_pos hv.hp
  have ht : v.g * CL v.p < k.θ := by
    linarith only [OutputError.low_scale hv hβα,hs,sqrt_pos.mpr hv.hg]
  have h := remove x y e A a (terminalQ y G R) ha hv.hg hq hv.hp.le ht
    (ref_nonneg y G R (fun _ => power_nonneg d w j v hv _))
    (fun i hi => by rw [on_low y d w j v i hi, add_comm]; rfl)
  refine ⟨h.1,h.2.trans_eq ?_⟩
  have hl : cross (x.join y a) e A v.g (v.p+v.g*CL v.p) = lowRef x y d w j v :=
    received_cross x y d w j v a ha hv
  rw [hl]
  rfl

def activeExcess (x : Word n) (d : Planes.Decomposition P Q) (w : ℝ)
    (j : Bool) (v : Reference) :=
  measuredPower x d w j (!j) j - Frames.count d w (!j) j * P0 v.g v.s

def directRef (x : Word n) (d : Planes.Decomposition P Q) (w : ℝ)
    (j : Bool) (v : Reference) :=
  (Frames.count d w (!j) j : ℝ) * log (P0 v.g v.s + v.g) +
    activeExcess x d w j v / (P0 v.g v.s + v.g)

/-- The pilot is fresh in the low coordinates. The second difference
on the right uses the entropy of the unconditioned non-low clean
reading and the residual observation given the interfering label. -/
def High (E A : ℝ) (f : Frame) (u : Row) : Prop :=
  remainder x y d w j k v a ≤
    directRef x d w (!j) v - FramePilotRef.loss x d w (!j) v k.θ +
      T.info + (Frames.count d w (!j) j : ℝ) * log v.g +
      (cleanHigh y d w j v - givenLabel y d w j v U) +
      shared T U a + OutputError.direct k v E + A + OutputError.rotation k v f u

theorem second (hv : Valid v δ) (hβα : v.β ≤ v.α) (hs : 6*√v.g ≤ k.θ)
    (hθ : k.θ ≤ 1) (ha : a^2 = v.g) (f : Frame) (i u : Row)
    (hn : i.n = Frames.count d w (!(!j)) (!j)) (hm : u.n = Frames.count d w (!j) j)
    (hl : f.k₀ = k₀ d w) (he : f.nE = nE d w)
    (hpi : i.mom.pp = activeExcess x d w (!j) v) (hpu : u.mom.pp = activeExcess y d w j v)
    (hli : i.mom.l = lowExcess x d w (!j) v) (hlu : u.mom.l = lowExcess y d w j v)
    (hei : i.mom.e = excess T) (heu : u.mom.e = excess U)
    (hdi : i.Dplus = FramePilotRef.loss x d w (!j) v 1)
    (hdu : u.Dplus = FramePilotRef.loss y d w j v 1)
    (hy : i.Y = (x.join y a).H v.g) (hd : i.Dstar = T.star U a)
    (hi : i.info = T.info) (hu : u.bU = U.cleanInfo 1)
    {E A : ℝ} (hh : High T U a E A f u)
    (herr : OutputError.cost k v f u τ E A ≤ i.err) :
    i.Y ≤ secondRef v f i u - i.Dplus - u.Dplus - i.Dstar + i.info + u.bU + i.err := by
  have hlow := (remove_low x y d w j k v a ha hv hβα hs).2
  have hp := loss_anti x d w (!j) v hv (Set.mem_Ioi.mpr t.θ_pos) (Set.mem_Ioi.mpr one_pos) hθ
  have hq : 0 ≤ τ := (TerminalScore.weighted axes y.p y.X Q₀ L (fun _ => 1)
    (fun _ => one_pos) (fun i => add_pos_of_nonneg_of_pos
      (ref_nonneg y F ref (fun _ => power_nonneg d w j v hv _) i) one_pos)).1
  have hc : 0 < C v.g v.s := add_pos one_pos (zero_lt_one.trans_le (OutputError.first_power hv))
  rw [High, cancel y d w j v U hv, (shared_entropy T U a ha hv.hg).2] at hh
  rw [OutputError.cost, OutputError.low] at herr
  rw [hy,secondRef,PhasePrice.second,AnglePrice.second,hn,hm,hl,he,hpi,hpu,hli,hlu,
    hei,heu,hdi,hdu,hd,hi,hu,log_mul hv.hg.ne' hc.ne']
  unfold lowRef at hlow
  unfold directRef cleanActiveRef at hh
  unfold activeExcess at *
  linarith only [hlow,hp,hq,hh,herr]

end Six.OutputSecond
