import Six.OutputSecondBound

/-! Split the direct pilot itself into low and high readings. The
high signal has the measured primed power. The joint divergence is
the pilot loss before degradation. -/

noncomputable section
namespace Six.OutputSecond

open Letters.Channel GaussianInputs PilotCharge FrameLabel FramePilotRef Comparison Real Finset
  Frames FrameCov FrameClean TerminalRows PhasePrice MeasureTheory InformationTheory
open scoped Classical RealInnerProductSpace ENNReal

variable {n : ℕ} (x : Word n) {P Q : Space n →ₗ[ℝ] Space n}
    (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool) (v : Reference)
    {δ θ : ℝ}

local notation "F" => design d w j x v
local notation "e" => EuclideanSpace.basisFun (Fin (PilotCharge.Design.dimK F)) ℝ
local notation "q" => powerAt x d w j v (FramePilotRef.power d w j v)

def activeSet : Finset (Fin (F).dimK) :=
  univ.filter (fun i =>
    tag d w ((Fintype.equivFin ↥((parts d w j)ᶜ : Finset d.Index)).symm i).val = (!j,j))

local notation "S" => activeSet x d w j v

theorem active_sum (f : d.Index → ℝ) :
    (∑ i ∈ S, powerAt x d w j v f i) =
      ∑ i, if tag d w i = (!j,j) then f i else 0 := by
  let L := (parts d w j)ᶜ
  let g (i : d.Index) := if tag d w i = (!j,j) then f i else 0
  have hs : (∑ i ∈ L, g i) = ∑ i, g i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hh : tag d w i ≠ (!j,j) := by
      intro h
      exact hi (by cases j <;> simp [L,parts,h])
    exact ite_eq_right hh
  refine Eq.trans ?_ hs
  rw [activeSet,sum_filter]
  change (∑ i, g ((Fintype.equivFin L).symm i).val) = _
  rw [← Equiv.sum_comp (Fintype.equivFin L) (fun i => g ((Fintype.equivFin L).symm i).val)]
  simp only [Equiv.symm_apply_apply]
  exact L.sum_attach g

theorem active_size : Fintype.card S = Frames.count d w (!j) j := by
  have h := active_sum x d w j v (fun _ => 1)
  simp only [powerAt,sum_const,nsmul_eq_mul,mul_one] at h
  rw [Fintype.card_coe,Frames.count]
  exact_mod_cast h

def signal (i : x.I) := FrameLabel.project e S (unitCenters x F i)

theorem signal_mean : (∫ i, signal x d w j v i ∂x.p.dist) = 0 := by
  rw [Letters.Entropy.Law.integral_dist]
  simp only [signal,unitCenters,← map_smul,← map_sum,x.centered,map_zero]

theorem signal_energy :
    (∫ i, ‖signal x d w j v i‖^2 ∂x.p.dist) = measuredPower x d w j (!j) j := by
  rw [Letters.Entropy.Law.integral_dist]
  simp only [signal,FrameLabel.project_energy,smul_eq_mul,mul_sum,EuclideanSpace.basisFun_inner,unitCenters]
  rw [sum_comm]
  refine Eq.trans ?_ (active_sum x d w j v (fun i => axisPower x (FrameLabel.direct d w j i)))
  exact sum_congr rfl fun i _ => (axisPower_sum x (FrameLabel.direct d w j
    ((Fintype.equivFin ↥((parts d w j)ᶜ : Finset d.Index)).symm i).val)).symm

def jointPilot (θ : ℝ) := LowConditional.joint e x.p (unitCenters x F) S (fun _ => θ)

instance (θ : ℝ) : IsProbabilityMeasure (jointPilot x d w j v θ) := by
  unfold jointPilot
  infer_instance

theorem joint_pilot_kl (hv : Valid v δ) (ht : 0 < θ) :
    klDiv (jointPilot x d w j v θ)
      ((normal (Fintype.card ((S)ᶜ : Finset _)) (v.p+θ)).prod
        (normal (Fintype.card S) (P0 v.g v.s+θ))) =
      ENNReal.ofReal (FramePilotRef.loss x d w j v θ/2) := by
  have hq : ∀ i, 0 < (q) i + θ :=
    fun _ => add_pos_of_nonneg_of_pos (power_nonneg d w j v hv _) ht
  have h := LowConditional.joint_kl e x.p (unitCenters x F) q S (fun _ => θ)
    (fun _ => ht) hq
  have hl (i) (hi : i ∈ (S)ᶜ) : (q) i + θ = v.p + θ := by
    have hn := mem_compl.mp hi
    simp only [activeSet,mem_filter,mem_univ,true_and] at hn
    simp only [powerAt,FramePilotRef.power,ite_eq_right hn]
  have ha (i) (hi : i ∈ S) : (q) i + θ = P0 v.g v.s + θ := by
    simp only [powerAt,FramePilotRef.power,ite_eq_left (mem_filter.mp hi).2]
  rw [LowAxes.block_normal _ _ hl, LowAxes.block_normal _ _ ha] at h
  exact h

theorem pilot_loss_nonneg (hv : Valid v δ) (ht : 0 < θ) :
    0 ≤ FramePilotRef.loss x d w j v θ :=
  HeatBlocks.D_nonneg e x.p (unitCenters x F) q (fun _ => θ) (fun _ => ht)
    (fun _ => add_pos_of_nonneg_of_pos (power_nonneg d w j v hv _) ht)

end Six.OutputSecond
