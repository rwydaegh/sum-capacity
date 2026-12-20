import Six.MeanDegradeStopAxes
import Six.MeanDegradeMobile
import Six.MeanDegradePartPower
import Six.RealStopSlots

/-! The two blocks in the flow are the two parts of the measured
high observation. Reindex before integrating the moving signal. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameBridge Frames
  Comparison Comparison.TwoRows FrameLabel Finset FrameClean CrossWeak EntranceReal EntranceReal.Stop
open scoped ENNReal Classical RealInnerProductSpace

section Parts
variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)
local notation "U" => parts d w (!j)
local notation "m" => Fintype.card U
local notation "row" => assigned d w (!j)
local notation "φ" => Fintype.equivFin U

theorem assigned_sum (l : Bool) (x : Space m) (r : ℝ) (g : d.Index → ℝ)
    (h : ∀ i (hi : i ∈ U), row i = some l → g i = r*(x (φ ⟨i,hi⟩))^2) :
    (∑ i ∈ univ.filter (fun i => row i = some l), g i) = r * partCost d w j l x := by
  let L (i : d.Index) := decide (Frames.tag d w i = (true,true))
  have hs : univ.filter (fun i => row i = some l) = (U).filter (fun i => L i = l) := by
    ext i
    rw [mem_filter,mem_filter,parts,mem_filter]
    simp only [mem_univ,true_and]
    have he (v : Bool) (x : Bool × Bool) (b : Bool) :
        (if (if v then x.swap else x).2 then some (if v then x.swap else x).1 else none) = some b ↔
          (if v then x.1 else x.2) = true ∧ decide (x = (true,true)) = b := by
      obtain ⟨r,s⟩ := x
      cases v <;> cases r <;> cases s <;> cases b <;> decide
    exact he (!j) (Frames.tag d w i) l
  rw [hs,sum_filter,← (U).sum_attach (fun i => if L i = l then g i else 0),partCost,
    ← Equiv.sum_comp φ (fun i => if channel d w j i = l then (x i)^2 else 0),mul_sum]
  change (∑ i : ↥U, if L i.val = l then g i.val else 0) = _
  refine sum_congr rfl fun i _ => ?_
  rw [channel_eq,Equiv.symm_apply_apply]
  change (if L i.val = l then g i.val else 0) =
    r * (if L i.val = l then (x (φ i))^2 else 0)
  by_cases hi : L i.val = l
  · rw [ite_eq_left hi,ite_eq_left hi]
    have hr : i.val ∈ univ.filter (fun t => row t = some l) := by
      rw [hs]
      exact mem_filter.mpr ⟨i.property,hi⟩
    exact h i.val i.property (mem_filter.mp hr).2
  · rw [ite_eq_right hi,ite_eq_right hi,mul_zero]

end Parts

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)
    {Ω : Type} (y : Word n)

local notation "σ" => EntranceReal.Stop.axes d w (!j) y v
local notation "ha" => stop_add d w (!j) y v
local notation "hc" => stop_smul d w (!j) y v
local notation "row" => assigned d w (!j)
local notation "E" => FrameLabel.direct d w (!j)
local notation "H" => factors row k v b
local notation "V" => RealFlow.extend row (fun _ => 1) (amp k v b b.ell)
local notation "e" => T.disclosure.experiment
local notation "Y" => T.originalPair D.ξ (dA k v b) (dE v b)
local notation "Q₀" => mobile (Ω := Ω) D b σ ha hc H V

theorem measured_mobile {δ c : ℝ} (hv : Valid v δ) (hsgn : c^2 = 1)
    (z : Ω × (e).Ω) (l : Bool) :
    (∑ i ∈ univ.filter (fun i => row i = some l), ⟪E i,c • Q₀ z⟫^2) =
      (interference k v l / (exp 1*b.ell)) * partCost d w j l (Y z.2).2 := by
  refine assigned_sum d w j l _ _ _ ?_
  intro i hi hr
  have hp : 0 < interference k v l := one_pos.trans_le (references k v hv l).1
  rw [real_inner_smul_right,mul_pow,hsgn,one_mul,
    mobile_coord D b σ ha hc row hv (fun _ => rfl) z i hi l hr,mul_pow,div_pow,
    sq_sqrt hp.le,sq_sqrt (mul_pos (exp_pos _) b.ell_pos).le]

end Six.MeanDegrade
