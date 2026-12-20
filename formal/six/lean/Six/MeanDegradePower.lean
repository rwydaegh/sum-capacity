import Six.MeanDegradePowerRows
import Six.MeanDegradeFlow
import Six.MeanDegradeFrame

/-! The signed trial has the physical second moments in both
high blocks. These identities use only the opposite word and the
conditional means in its own disclosure experiment. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameBridge Frames
  Comparison Comparison.TwoRows FrameLabel Finset FrameClean CrossWeak EntranceReal EntranceReal.Stop
  FrameCov
open scoped ENNReal Classical RealInnerProductSpace

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Ω → Space (pilotSize d w (!j) + highSize d w (!j)))
    (c₀ : ℝ) (y : Word n) (hf : Measurable F) (hi : MemLp F 2 μ) (f : Frame) (z : Row)

local notation "I" => replacement D b F c₀ y hf hi
local notation "row" => assigned d w (!j)
local notation "E" => FrameLabel.direct d w (!j)
local notation "e" => T.disclosure.experiment
local notation "Y" => T.originalPair D.ξ (dA k v b) (dE v b)
local notation "A" => highAxis d w j
local notation "M" => (v.z-v.g^2*v.r)
local notation "P₀" => PhasePrice.P0 v.g v.s

set_option maxHeartbeats 650000 in
theorem replacement_power {δ : ℝ} (hv : Valid v δ) (hsgn : c₀^2 = 1)
    (hn : z.n = Fintype.card (active d w j))
    (hp : z.mom.p = (∑ i, axisPower x (A i)) - z.n*P₀)
    (hπ : z.mom.pi = v.g*(∑ i, axisPower x ((e).shared i)) - f.nE*v.z)
    (he : z.mom.e = error e - f.nE*(v.g*v.r)) :
    (I).Power row E k v f z := by
  intro l
  have hh (i : d.Index) : MemLp (fun u => ⟪E i,(I).Q u⟫) 2 (μ.prod (e).law) :=
    (I).iq.continuousLinearMap_comp (innerSL ℝ (E i))
  have hr (u : Ω × (e).Ω) :
      (∑ i ∈ univ.filter (fun i => row i = some l), ⟪E i,(I).Q u⟫^2) =
        (interference k v l / (exp 1*b.ell)) * partCost d w j l (Y u.2).2 :=
    measured_mobile D b y hv hsgn u l
  rw [← integral_finsetSum _ (fun i _ => (hh i).integrable_sq)]
  simp only [hr,integral_const_mul]
  rw [integral_fun_snd (fun u => partCost d w j l (Y u).2),probReal_univ,one_smul,
    part_power D b hv,(references k v hv l).2.2.2,add_sub_cancel_right]
  have hM : 0 < M := one_pos.trans_le (references k v hv true).1
  have hP : 0 < P₀+k.θ :=
    pos_of_mul_pos_right (one_pos.trans_le (references k v hv false).1) hv.hg.le
  have hl := b.ell_pos
  cases l <;> simp only [TwoRows.length,interference,signalExcess,
    Bool.false_eq_true,ite_false,ite_true,hp,hπ,he,hn] <;> field_simp <;> ring

end Six.MeanDegrade
