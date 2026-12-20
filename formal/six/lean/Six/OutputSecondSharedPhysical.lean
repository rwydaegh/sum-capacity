import Six.OutputSecondSharedMeasure
import Six.OutputSecondCanonical
import Six.OutputAxesPrime
import Six.OutputAxesDecode

/-! The shared output on the two actual sender tables. The direct
symbol is read in its original ordering. The interference uses the
unrotated part, including its original Gaussian component. -/

noncomputable section
namespace Six.OutputSecond
open Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison FrameClean PilotCharge
  MeasureTheory InformationTheory PhasePrice Real ProbabilityTheory
open scoped ENNReal Classical

variable {n : ℕ} {x y : Word n} {P Q : Space n →ₗ[ℝ] Space n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool} {v : Reference} {k : Constants}
    {t : Scales k v}
    (T : Table t x d w (!j)) (U : Table t y d w j) (a : ℝ)
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
   
    (μ : Measure Ω) [IsProbabilityMeasure μ]

local notation "F" => design d w (!j) x v
local notation "G" => design d w j y v
local notation "l" => dimL x d w (!j) v
local notation "m" => dimA x d w (!j) v
local notation "r" => Fintype.card (parts d w (!j))
local notation "b" => MeanDegrade.count d w j
local notation "q" => Fintype.card (AngleTerminal.indices d w)
local notation "bb" => blocks x y d w j v
local notation "ν" => Measure.prod x.p.dist (normal l k.θ)
local notation "ρ" => tableLaw x k F T.s T.hw T.hp
local notation "Φ" => Direct x F
local notation "P₀" => Measure.prod ρ μ
local notation "A" => terminalAxes y G
local notation "J" => lowSet y d w j v
local notation "H" => restSplit d w j
local notation "B" => cleanSplit x d w j v
local notation "B₀" => primeSplit x y d w j v

variable  {O : Ω → Space (Fintype.card (parts d w (!j))) × Space (dimA x d w (!j) v)}
    {L : Ω → Tag y (design d w j y v)}

local notation "K" => (fun z : Φ => Prod.fst (Prod.fst z))
local notation "N" => (fun z : Φ => Prod.snd (Prod.fst z))
local notation "V" => (fun z : Φ => ((@id (Space r)) (PilotCharge.Design.symbol F (Prod.snd z))))
local notation "X" => (Prod.fst ∘ B ∘ O)
local notation "X₀" => (Prod.fst ∘ B₀ ∘ O)
local notation "Y₀" => (Prod.snd ∘ B₀ ∘ O)
local notation "D" => (fun z : Φ × Ω => V (Prod.fst z) + a • Prod.fst (O (Prod.snd z)))
local notation "E" => (Prod.snd ∘ H ∘ D)
local notation "L₀" => (fun z : Φ × Ω => (Prod.fst (Prod.fst z),L (Prod.snd z)))

variable {I : Ω → Fin (design d w j y v).count}
    {Z : Ω → Space (design d w j y v).dimV}

set_option maxHeartbeats 350000 in
theorem physical_shared (hg : 0 < v.g) (ha : a^2 = v.g)
    (hj : MeasurePreserving (fun z => ((L z,I z),Z z)) μ
      ((tableLaw y k G U.s U.hw U.hp).prod (stdGaussian (Space (G).dimV))))
    (he : ∀ z, Y₀ z = (G).symbol (I z) + Z z)
    (hk : givenD P₀ L₀ E (normal q v.g) ≠ ∞) : sideH P₀ L₀ E v.g = shared T U a := by
  have hh (z : Φ × Ω) :
      E z = ResidualProject.project d w (!j) (V z.1) +
        a • ResidualProject.project d w j ((G).symbol (I z.2) + Z z.2) := by
    change ((H) (V z.1 + a • (O z.2).1)).2 = _
    rw [restSplit_add,restSplit_smul,Prod.snd_add,Prod.smul_snd,restSplit_right]
    have h₀ := sharedDecode_prime x d w j v y (O z.2)
    rw [sharedDecode_apply] at h₀
    rw [h₀]
    exact congrArg (fun z' => ResidualProject.project d w (!j) (V z.1) +
      a • ResidualProject.project d w j z') (he z.2)
  exact shared_measure x y k F G T.s U.s T.hw U.hw T.hp U.hp
    (FrameCleanRef.shared d w (!j)) (FrameCleanRef.shared d w j)
    (ResidualProject.order d w (!j)) (ResidualProject.order d w j)
    a μ hj (ResidualProject.project_std d w j) ha hg hh hk

end Six.OutputSecond
