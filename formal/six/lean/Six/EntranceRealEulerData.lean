import Six.HighSeed
import Six.RealStopBound
import Six.MeanDegradeFrame

/-! The two measured rows supply all powers, start inequalities and
warm deviations used by the physical entrance construction. -/

noncomputable section
namespace Six.EntranceReal.Measured

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameCov Frames
  Comparison Comparison.TwoRows FrameBridge FrameLabel FrameClean
  TerminalRows AngleBridge AngleTerminal

section

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w (!j)) (U : Table t y d w j) (a : ℝ)
    (f : Frame) (i z : Row)

structure RowData : Prop where
  loss : i.Dstar = T.star U a
  direct : i.eB = T.disclosure.residualPower (highAxis d w j)
  start : Stop.StartBound x y d w (!j) k v a f i z
  planes : f.B = Frames.B d w
  opposite : z.eB = U.disclosure.residualPower (highAxis d w (!j))
  shared₁ : i.mom.e = T.disclosure.residualPower (AngleTerminal.shared d w (!j)) - f.nE*(v.g*v.r)
  shared₂ : z.mom.e = U.disclosure.residualPower (AngleTerminal.shared d w j) - f.nE*(v.g*v.r)
  count : f.nE = Frames.nE d w
  axes : z.n = Fintype.card (Frames.active d w j)
  power : z.mom.p = (∑ l, axisPower y (highAxis d w j l)) - z.n*PhasePrice.P0 v.g v.s
  common : z.mom.pi = v.g*(∑ l, axisPower y (U.disclosure.experiment.shared l)) - f.nE*v.z

end

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    {δ : ℝ} (hv : Valid v δ) (a₁ a₂ : ℝ)
    {t : Scales k v}
    (T : Table t x d (width k v.g) false) (U : Table t y d (width k v.g) true)
    (b : Heats) (u : ℝ) (hu : 0 ≤ u) (hu' : k.θ + u < 1)
    (i j : Row)

local notation "w₀" => width k v.g
local notation "f" => common x y k v d
local notation "r₁" => read₁ x y k v d hv a₁ T U b u hu hu' i
local notation "r₂" => read₂ x y k v d hv a₂ T U b u hu hu' j

set_option maxHeartbeats 850000 in
theorem rows (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g) :
    RowData T U a₁ f r₁ r₂ ∧ RowData U T a₂ f r₂ r₁ := by
  let l := FrameResidual.measure T U a₁ hv.hg (assign (t := t) (x := x)
    (d := d) (w := w₀) (j := false) u hv hu hu'.le (priced T b i))
  let r := FrameResidual.measure U T a₂ hv.hg (assign (t := t) (x := y)
    (d := d) (w := w₀) (j := true) u hv hu hu'.le (priced U b j))
  let l' := input₁ x y k v d a₁ (filled₁ x y k v d hv a₁ T l) hv T.disclosure
  let r' := input₂ x y k v d a₂ (filled₂ x y k v d hv a₂ U r) hv U.disclosure
  constructor
  · refine ⟨rfl,rfl,Stop.start₁ x y k v d hv a₁ a₂ l' r' ha₁,
      rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
    · rw [Fintype.card_coe,active_card]
      rfl
    · have hh := active_sum d w₀ true (fun _ z => axisPower y z)
      simp only [Bool.not_true,ite_true] at hh
      exact congrArg (fun p => p-(r₂).n*PhasePrice.P0 v.g v.s) hh
    · exact congrArg (fun p => v.g*p-(f).nE*v.z) (AngleTerminal.shared_power y d w₀ true).symm
  · refine ⟨rfl,rfl,Stop.start₂ x y k v d hv a₁ a₂ l' r' ha₂,
      rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
    · rw [Fintype.card_coe,active_card]
      rfl
    · have hh := active_sum d w₀ false (fun z _ => axisPower x z)
      simp only [Bool.not_false,Bool.false_eq_true,ite_false] at hh
      exact congrArg (fun p => p-(r₁).n*PhasePrice.P0 v.g v.s) hh
    · exact congrArg (fun p => v.g*p-(f).nE*v.z) (AngleTerminal.shared_power x d w₀ false).symm

set_option maxHeartbeats 550000 in
theorem deviations (ha₁ : a₁^2 = v.g) (ha₂ : a₂^2 = v.g)
    (hδ : t.δ ≤ 1) (hW : 1/t.r ≤ t.W) (hk : t.W*t.δ ≤ k.res)
    (hsmall : 64*3*v.g ≤ t.δ*t.r) (hpair : 32*3/t.r ≤ t.W) :
    T.dev t.r ≤ t.W * Comparison.residual v r₁ r₂ ∧
    U.dev t.r ≤ t.W * Comparison.residual v r₂ r₁ := by
  have hx : v.g*v.r ≤ 3*v.g := by
    rw [mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left hv.near.r_hi hv.hg.le
  exact ⟨(T.residual_bounds r₁ r₂ rfl hv.hg hδ hW hk
      (T.shared_bound U a₁ a₂ 3 ha₁ ha₂ hv.hg hx le_rfl hδ hsmall hpair)).1,
    (U.residual_bounds r₂ r₁ rfl hv.hg hδ hW hk
      (U.shared_bound T a₂ a₁ 3 ha₂ ha₁ hv.hg hx le_rfl hδ hsmall hpair)).1⟩

end Six.EntranceReal.Measured
