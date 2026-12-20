import Six.EntranceRealSelection
import Six.EntranceRealPadding

/-! The joint posterior experiment of the two actual clean tables.
Only the shared part of the second symbol enters this observation.
The private cost, shared cost and correlation bound agree with the
quantities for the two tables on the original channel frame. -/

noncomputable section
namespace Six.EntranceReal.Measured

open Letters Letters.Channel Letters.Entropy Letters.ShiftLaw
  MeasureTheory ProbabilityTheory Comparison PilotCharge FrameLabel FrameClean FrameBridge
  Finset Real Label
open scoped RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j j' : Bool}
    (T : Table t x d w j) (U : Table t y d w j') (a : ℝ)

local notation "F" => FrameLabel.design d w j x v
local notation "G" => FrameLabel.design d w j' y v
local notation "S" => FrameCleanRef.shared d w j
local notation "h" => ResidualProject.order d w j

def padded (x y : Word n) (d : Planes.Decomposition P Q) (w : ℝ) (j j' : Bool)
    (v : Reference) (i : Fin (FrameLabel.design d w j' y v).count) :=
  Padding.pad (FrameLabel.design d w j x v).basis (FrameCleanRef.shared d w j)
    (ResidualProject.order d w j)
    (ResidualProject.project d w j' ((FrameLabel.design d w j' y v).symbol i))

local notation "V" => padded x y d w j j' v

def original := Pilots.coarse x y k F G T.s U.s T.hw U.hw S
  (Pair.signal (F).symbol V a) T.hp U.hp

theorem private_cost :
    (original T U a).privateCost = T.disclosure.residualPower (highAxis d w (!j)) := by
  refine (Pilots.private_cost x y k F G T.s U.s T.hw U.hw T.hp U.hp S V a ?_).trans
    T.measured.2.symm
  exact fun l hl i => Padding.private_zero (F).basis S h l (mem_compl.mp hl) _

set_option maxHeartbeats 550000 in
theorem shared_cost (hg : 0 < v.g) :
    (original T U a).sharedCost v = T.star U a := by
  unfold original
  rw [Pilots.shared_cost x y k F G T.s U.s T.hw U.hw T.hp U.hp S V a v h hg]
  have he : (fun i => ResidualProject.read (F).basis S h ((V) i)) =
      (fun i => ResidualProject.project d w j' ((G).symbol i)) :=
    funext fun _ => Padding.read_pad (F).basis S h _
  rw [he]
  rfl

private theorem centered {l m r : ℕ} (p : Law (Fin r)) (X : Fin r → Space l)
    (L : Space l →ₗ[ℝ] Space m) (t : ℝ) :
    units t (center p (fun i => L (X i))) = fun i =>
      L (units t X i - t⁻¹ • (∑ j, p.prob j • X j)) := by
  funext i
  simp only [units,center,map_sub,map_sum,map_smul,smul_sub]

set_option maxHeartbeats 550000 in
theorem correlation (ha : a^2 = v.g) :
    ∀ᵐ z ∂(original T U a).μ, Heat.Correlation ((original T U a).q z)
      (units (√((1+v.g)*t.r)) ((original T U a).X z)) t.δ := by
  refine Pilots.correlation x y k F G T.s U.s T.hw U.hw T.hp U.hp S V a
    ha t.r_pos t.δ_pos T.optimal U.optimal ?_
  intro p ho
  let L := ResidualProject.project d w j'
  let m := (√t.r)⁻¹ • (∑ i, p.prob i • (G).symbol i)
  have he : units (√t.r) (center p V) = fun i =>
      Padding.pad (F).basis S h (L (units (√t.r) (G).symbol i - m)) := by
    exact centered p (G).symbol ((Padding.pad (F).basis S h).comp L) _
  rw [he]
  exact Padding.correlation (F).basis S h p _ L (ResidualProject.project_std d w j')
    (ResidualProject.project_std d w j) t.δ_pos (NoGain.translate ho m)

end Six.EntranceReal.Measured
