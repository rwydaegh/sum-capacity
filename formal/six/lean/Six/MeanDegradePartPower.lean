import Six.MeanDegradeWarm
import Six.HighWitness

/-! The two squared powers of the unheated high signal, measured in
the ambient frame. The private block is a pilot and the shared block
is the mean conditional on the disclosed information. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel Real FrameBridge Frames
  Comparison FrameLabel Finset WeakPartnerReal AngleGeometry AngleBridge FrameClean CrossWeak
open scoped ENNReal Classical RealInnerProductSpace

section Projection
variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool)
local notation "A" => active d w j
local notation "E" => AngleTerminal.indices d w
local notation "U" => parts d w (!j)
local notation "m" => Fintype.card U
local notation "r" => Fintype.card E
abbrev partsIndex := ↥(A) ⊕ Fin r
local notation "I" => partsIndex d w j

def channel (i : Fin m) : Bool := (coordinate d w j i).isRight

def partCost (q : Bool) (x : Space m) :=
  ∑ i : Fin m, if channel d w j i = q then (x i)^2 else 0

theorem channel_eq (i : Fin m) :
    channel d w j i = decide (Frames.tag d w ((Fintype.equivFin U).symm i).val = (true,true)) := by
  by_cases h : i ∈ FrameCleanRef.shared d w (!j)
  · rw [channel,WeakPartnerReal.coordinate,dite_eq_left h]
    exact (decide_eq_true (mem_filter.mp h).2).symm
  · have hh : Frames.tag d w ((Fintype.equivFin U).symm i).val ≠ (true,true) :=
      fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)
    rw [channel,WeakPartnerReal.coordinate,dite_eq_right h]
    exact (decide_eq_false hh).symm

theorem cost_meas (q : Bool) : Measurable (partCost d w j q) := by
  unfold partCost
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  split <;> fun_prop

theorem cost_projection (b : Heats) (q : Bool) (u : V A) (z : Space r) :
    partCost d w j q (WeakPartnerReal.project (positions d w j) b (AngleTerminal.pack u z)) =
      exp 1*b.ell * (if q then ‖z‖^2 else ‖u‖^2) := by
  let e : Fin m ≃ (I) := Equiv.ofBijective (coordinate d w j)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨coordinate_injective d w j,by
      rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,part_count,Bool.not_not]⟩)
  let f (i : I) := if i.isRight = q then exp 1*b.ell * (Sum.elim (⇑u) (⇑z) i)^2 else 0
  have he (i : Fin m) :
      (if channel d w j i = q then
        (WeakPartnerReal.project (positions d w j) b (AngleTerminal.pack u z) i)^2 else 0) =
        f (e i) := by
    rw [WeakPartnerReal.project,PiLp.smul_apply,smul_eq_mul,read_pack,mul_pow,
      sq_sqrt (mul_pos (exp_pos _) b.ell_pos).le]
    rfl
  rw [partCost,sum_congr rfl (fun i _ => he i),Equiv.sum_comp e f,Fintype.sum_sum_type]
  cases q <;> simp [f,EuclideanSpace.real_norm_sq_eq,mul_sum]

end Projection

section Measured
variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x : Word n}
    {d : Planes.Decomposition P Q} {w : ℝ} {j : Bool}
    {T : Table t x d w j} (D : T.PilotDraw) (b : Heats)

local notation "e" => T.disclosure.experiment
local notation "A" => highAxis d w j
local notation "Y" => T.originalPair D.ξ (dA k v b) (dE v b)
local notation "M" => (v.z-v.g^2*v.r)
local notation "P₀" => PhasePrice.P0 v.g v.s

theorem part_power {δ : ℝ} (hv : Valid v δ) (q : Bool) :
    (∫ z, partCost d w j q (Y z).2 ∂(e).law) =
      exp 1*b.ell * (if q then v.g/M * ((∑ i, FrameCov.axisPower x ((e).shared i)) - error e)
        else ((∑ i, FrameCov.axisPower x (A i)) + k.θ*Fintype.card (active d w j))/(P₀+k.θ)) := by
  have hs : 0 < M := one_pos.trans_le (TwoRows.references k v hv true).1
  have hp : 0 < P₀+k.θ :=
    pos_of_mul_pos_right (one_pos.trans_le (TwoRows.references k v hv false).1) hv.hg.le
  let f := WeakPartnerReal.project (positions d w j) b
  have hf : Measurable f := project_meas (positions d w j) b
  have hm := (T.original_meas D.ξ (dA k v b) (dE v b) D.measurable).snd
  have hc := cost_meas d w j q
  have he : (e).law.map (fun z => (Y z).2) = (original e k v A).map f :=
    T.projected_law D.ξ b D.coords
  have hh (z : (e).Ω) : partCost d w j q
      (f (AngleTerminal.word x k v A (e).msg (e).noise (e).mean z)) =
        exp 1*b.ell * (if q then ‖√(v.g/M) • (e).mean z‖^2 else
          ‖AngleTerminal.high x k v A (e).msg (e).noise z‖^2) :=
    cost_projection d w j b q _ _
  rw [← integral_map hm.aemeasurable hc.aestronglyMeasurable,he]
  refine (integral_map (μ := original e k v A) hf.aemeasurable hc.aestronglyMeasurable).trans ?_
  refine (integral_map (μ := (e).law) (measurable_word e k v A).aemeasurable
    (hc.comp hf).aestronglyMeasurable).trans ?_
  refine (integral_congr_ae (μ := (e).law) (ae_of_all _ hh)).trans ?_
  rw [integral_const_mul]
  cases q
  · exact congrArg (exp 1*b.ell * ·) (pilot_energy e k v A hp)
  · simp only [ite_true,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      sq_sqrt (div_pos hv.hg hs).le,integral_const_mul,shared_energy]

end Measured
end Six.MeanDegrade
