import Six.FrameCleanRef
import Six.PilotClean

/-!
# Clean readings for one selector on the actual frame

The same finite posterior table determines the residual powers, label
information, clean information, and averaged conditional divergence.
-/

noncomputable section
namespace Six.FrameClean

open Letters.Channel Letters.ShiftLaw Comparison FrameBridge FrameLabel PilotCharge
open Frames Real MeasureTheory PhasePrice

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n}

/-- Pilot and label parameters preceding the finite maximization. -/
structure Scales (k : Constants) (v : Reference) where
  r : ℝ
  δ : ℝ
  ξ : ℝ
  W : ℝ
  θ_pos : 0 < k.θ
  r_pos : 0 < r
  r_small : r < 1/8
  δ_pos : 0 < δ
  ξ_pos : 0 < ξ
  ξ_small : ξ < 1
  W_large : 1 ≤ W
  label : FineInformation.lossK r δ ξ * W ≤ k.label
  small : v.g * v.r ≤ r/2
  private_nonnegative : 0 ≤ v.g * v.r

variable {k : Constants} {v : Reference} (t : Scales k v)

structure Table (x : Word n) (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) where
  s : Labels x k (design d w j x v)
  hw : Measurable (fun y => (s y).weight.prob)
  hp : Measurable (fun y a => ((s y).post a).prob)
  optimal : ∀ y, (s y).Optimal (units (√t.r) (design d w j x v).symbol) (1+t.δ)

theorem table_exists (x : Word n) (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) :
    Nonempty (Table t x d w j) := by
  obtain ⟨s, hw, hp, ho⟩ := PilotCharge.select x k (design d w j x v) t.r t.δ
  exact ⟨⟨s, hw, hp, ho⟩⟩

/-- Gaussian reference expression for the A′ and L blocks, including
the measured power corrections. -/
def pilotRef (v : Reference) (f : Frame) (r : Row) :=
  r.n * log (C v.g v.s) + f.k₀ * log (CL v.p) + r.mom.pp / C v.g v.s + r.mom.l / CL v.p

theorem cleanRef_eq (v : Reference) (f : Frame) (r : Row) :
    cleanRef v f r = pilotRef v f r + f.nE * log (1+v.g*v.r) + r.mom.e/(1+v.g*v.r) := by
  unfold cleanRef PhasePrice.clean AnglePrice.clean Cs pilotRef
  ring

namespace Table

variable {t} {x : Word n} {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    (T : Table t x d w j)

local notation "F" => design d w j x v
local notation "E" => FrameCleanRef.shared d w j

def info := ∫ y, inputInfo x k F T.s y ∂law x k F

def dev (u : ℝ) := ∫ y, deviation x k F T.s u y ∂law x k F

def cleanInfo (u : ℝ) := bU x k F T.s u

def change := T.cleanInfo 1 - T.cleanInfo (1+t.ξ)

def powers (l : Disclosure x d w j) : Prop :=
  l.residualPower (AngleTerminal.shared d w j) = ∫ y, partEnergy x k F T.s E y ∂law x k F ∧
  l.residualPower (highAxis d w (!j)) = ∫ y, partEnergy x k F T.s Eᶜ y ∂law x k F

theorem clean (l : Disclosure x d w j) (hl : T.powers l) (f : Frame) (r : Row)
    (hO : r.O = x.H 1) (hn : f.nE = (nE d w : ℝ))
    (he : r.mom.e = l.residualPower (AngleTerminal.shared d w j) - nE d w * (v.g * v.r))
    (hb : r.eB = l.residualPower (highAxis d w (!j)))
    (hplus : r.Dplus = pilotRef v f r - pilotH x F)
    (hD : r.D₁ = T.dev 1) (hu : r.bU = T.cleanInfo 1) :
    r.O = cleanRef v f r - r.Dplus + r.eB - r.D₁ + r.bU := by
  have hh := PilotCharge.clean x k F T.s E t.private_nonnegative
    (by
      intro i
      have hu := FrameCleanRef.reference d w j x v i
      exact hu.trans (by congr 1)) T.hw T.hp
  erw [FrameCleanRef.shared_card d w j] at hh
  rw [hO, hh, cleanRef_eq, hplus, hn, he, hb, hl.1, hl.2, hD, hu]
  unfold dev cleanInfo
  ring

theorem change_nonneg : 0 ≤ T.change := by
  apply sub_nonneg.mpr
  exact bU_anti x k F T.s t.θ_pos T.hw T.hp (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (add_pos one_pos t.ξ_pos))
    (le_add_of_nonneg_right t.ξ_pos.le)

/-- Fill the information and reference fields from the actual pilot
and the selected posteriors. The argument p is the measured Gaussian
reference term for the two pilot blocks. -/
def fill (p : ℝ) (i : Row) : Row :=
  { i with
    Dplus := p - pilotH x F
    D₁ := T.dev 1
    J := T.change
    hJ := T.change_nonneg
    bU := T.cleanInfo 1
    info := T.info }

/-- The second output, residual and exceptional-event estimates on
the selected table. -/
structure Pending (f : Frame) (r u : Row) : Prop where
  second : r.Y ≤ secondRef v f r u - r.Dplus - u.Dplus - r.Dstar + r.info + u.bU + r.err
  residual₁ : r.D₁ ≤ k.res * residual v r u
  err : v.a*r.err ≤ 2*v.a*k.θ*f.B + k.fine*√(√v.g)*
    ((r.J+residual v r u+r.R)+(u.J+residual v r u+u.R)+v.g*f.B)
  warm : T.dev t.r ≤ t.W * residual v r u

theorem facts (l : Disclosure x d w j) (hl : T.powers l) (f : Frame) (r u : Row)
    (hO : r.O = x.H 1) (hn : f.nE = (nE d w : ℝ))
    (he : r.mom.e = l.residualPower (AngleTerminal.shared d w j) - nE d w * (v.g * v.r))
    (hb : r.eB = l.residualPower (highAxis d w (!j)))
    (hplus : r.Dplus = pilotRef v f r - pilotH x F)
    (hD : r.D₁ = T.dev 1) (hu : r.bU = T.cleanInfo 1) (hi : r.info = T.info)
    (hJ : r.J = T.change) (h : T.Pending f r u) :
    FrameLabel.Facts d w j x v k f r u := by
  refine ⟨h.second, T.clean l hl f r hO hn he hb hplus hD hu, h.residual₁, h.err,
    T.s, ⟨?_⟩⟩
  exact ⟨t.r,t.δ,t.ξ,t.W,t.r_pos,t.r_small,t.δ_pos,t.ξ_pos,t.ξ_small,t.W_large,
    t.label,t.small,t.private_nonnegative,FrameLabel.reference d w j x v,T.hw,T.hp,T.optimal,
    hi,(output_le_bU x k F T.s t.θ_pos 1).trans_eq hu.symm,
    (drop x k F T.s t.θ_pos t.ξ_pos).trans_eq hJ.symm,h.warm⟩

end Table
end Six.FrameClean
