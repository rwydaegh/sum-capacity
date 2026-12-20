import Six.OutputSecondCanonical
import Six.OutputSecondRemain
import Six.OutputSecondMixture
import Six.OutputAxesPrime
import Six.OutputAxesDecode

/-! The three-block inequality in the physical coordinates of the
selected pair of tables. Each entropy is evaluated on the independent
product of the two sender experiments. -/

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
    [StandardBorelSpace Λ] [Nonempty Λ]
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

variable {C : Ω → Λ} {O : Ω → Space (Fintype.card (parts d w (!j))) × Space (dimA x d w (!j) v)}
    {L : Ω → Tag y (design d w j y v)} {M : Tag x (design d w (!j) x v) → Space (MeanDegrade.count d w j)}

local notation "K" => (fun z : Φ => Prod.fst (Prod.fst z))
local notation "N" => (fun z : Φ => Prod.snd (Prod.fst z))
local notation "V" => (fun z : Φ => ((@id (Space r)) (PilotCharge.Design.symbol F (Prod.snd z))))
local notation "CN" => (fun z => (C z,L z))
local notation "X" => (Prod.fst ∘ B ∘ O)
local notation "X₀" => (Prod.fst ∘ B₀ ∘ O)
local notation "Y₀" => (Prod.snd ∘ B₀ ∘ O)
local notation "D" => (fun z : Φ × Ω => V (Prod.fst z) + a • Prod.fst (O (Prod.snd z)))
local notation "S" => (fun z : Φ × Ω => ((K (Prod.fst z),C (Prod.snd z)),N (Prod.fst z)))
local notation "E" => (Prod.snd ∘ H ∘ D)
local notation "T₀" => (fun z => (S z,E z))
local notation "R" => (fun z : Φ × Ω => X (Prod.snd z) + a⁻¹ • (Prod.fst ((H) (V (Prod.fst z))) - M (Prod.fst (Prod.fst z))))
local notation "L₀" => (fun z : Φ × Ω => (Prod.fst (Prod.fst z),L (Prod.snd z)))

def increment (C : Ω → Λ) (O : Ω → Space r × Space m) (M : Tag x F → Space b) :=
  conditionalH P₀ (fun z : Φ × Ω => (cleanSplit x d w j v (O z.2)).1 +
    a⁻¹ • ((restSplit d w j ((F).symbol z.1.2)).1 - M z.1.1))
    (fun z => (((z.1.1.1,C z.2),z.1.1.2),
      (restSplit d w j ((show Space r from (F).symbol z.1.2) + a • (O z.2).1)).2)) 1 -
  conditionalH P₀ (fun z : Φ × Ω => (cleanSplit x d w j v (O z.2)).1)
    (fun z => (((z.1.1.1,C z.2),z.1.1.2),
      (restSplit d w j ((show Space r from (F).symbol z.1.2) + a • (O z.2).1)).2)) 1

private theorem close_remaining {c p i y s t j f e r' l' : ℝ}
    (hf : c ≤ s + p) (hu : s + i ≤ y + (t - j) + f + e + r') (hr : r' ≤ l') :
    c + i ≤ p + y + (t - j) + f + e + l' := by
  linarith only [hf,hu,hr]

set_option maxHeartbeats 550000 in
theorem physical_remainder (hg : 0 < v.g) (ha : a^2 = v.g)
    (ho : MeasurePreserving O μ (bb).clean)
    (hc : Measurable C) (hl : Measurable L) (hm : Measurable M) (hm' : MemLp (M ∘ Prod.fst) 2 ρ)
    (hi : mi μ O CN ≠ ∞)
    (hclean : MemLp Y₀ 2 μ → conditionalKL μ Y₀ (fun z => (CN z,X₀ z)) 1 ≠ ∞ →
      conditionalH μ Y₀ (fun z => (CN z,X₀ z)) 1 = givenLabel y d w j v U)
    (hshared : givenD P₀ L₀ E (normal q v.g) ≠ ∞ → sideH P₀ L₀ E v.g = shared T U a)
    {f : Frame} {u : Row}
    (hrotate : MemLp X 2 μ → conditionalKL μ X CN 1 ≠ ∞ →
      conditionalH μ X CN 1 - conditionalH μ X₀ CN 1 ≤ OutputError.rotation k v f u) :
    mi μ O C ≠ ∞ ∧
    restEntropy («r» := r) («l» := l) («m» := m) bb μ ν k a Prod.fst Prod.snd O C + 2 * (mi μ O C).toReal ≤
      T.info + (Frames.count d w (!j) j : ℝ) * log v.g +
      (cleanHigh y d w j v - givenLabel y d w j v U) +
      shared T U a + increment (j := j) T a μ C O M + OutputError.rotation k v f u := by
  have hf := physical_pilot (j := j) T μ y a hc ho.measurable
  have hv : Measurable V := (measurable_of_finite (F).symbol).comp measurable_snd
  have hv' : MemLp V 2 ρ := finite_signal ρ (F).symbol measurable_snd
  have hx (z) : ((B) z).1 = ((H) z.1).1 := by rw [cleanSplit_apply]
  have hE (z : Φ × Ω) :
      E z = sharedOutput x d w j v V a ((B (O z.2)).2,z.1) :=
    sharedOutput_apply x d w j v V a (O z.2) z.1
  obtain ⟨hi',hx',hk,_,_,hp⟩ :=
    remaining (C := C) (O := O) (L := L) («K» := K) («N» := N) (M := M)
      («V» := V) (tag := id) (T := sharedOutput x d w j v V a)
      μ ρ (projected y A J) (highChange x y d w j v) B B₀ H
      hg ha hc ho.measurable hl (physical_marginal μ ho) (highChange_size x y d w j v)
      (highChange_norm x y d w j v) (highChange_normal x y d w j v 1) hi
      (clean_total x d w j v) (cleanSplit_norm x d w j v) (primeSplit_norm x y d w j v)
      (cleanSplit_normal x d w j v 1) (primeSplit_normal x y d w j v 1) hx hv
      measurable_fst.fst measurable_fst.snd hm hv' hm' (restSplit_size d w j)
      (restSplit_norm d w j) (restSplit_normal d w j) (restSplit_add d w j)
      (restSplit_smul d w j a) measurable_id (sharedOutput_measurable x d w j v V a hv)
      hE hclean hshared
  have hb : b = Frames.count d w (!j) j :=
    (dimA_count y d w j v).symm.trans (active_size y d w j v)
  rw [physical_entropy y d w j v] at hp
  have hg' := close_remaining hf hp (hrotate hx' hk)
  rw [← hb]
  exact ⟨hi',hg'⟩

end Six.OutputSecond
