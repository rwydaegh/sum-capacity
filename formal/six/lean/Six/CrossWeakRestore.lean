import Six.CrossWeakCovariance

/-! # Adding the independent noise left over from the allocation -/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel GaussianInputs Concatenation Finset Frames Comparison Real DirectSim
  FrameLabel MeasureTheory ProbabilityTheory HeatBlocks FineRotation
open scoped Classical RealInnerProductSpace

variable {ι : Type} (S : Finset ι)

theorem block_add (R W V : ι → ℝ)
    (hr : ∀ i ∈ S, 0 ≤ R i) (hw : ∀ i ∈ S, 0 ≤ W i)
    (he : ∀ i ∈ S, R i + W i = V i) :
    MeasurePreserving (fun z => z.1 + z.2)
      ((LowAxes.block S R).prod (LowAxes.block S W)) (LowAxes.block S V) := by
  let e := DirectSim.basis (Fintype.card S)
  let f := fun (r : ι → ℝ) (i : Fin (Fintype.card S)) => r ((Fintype.equivFin S).symm i).val
  have hh := FineBlock.gaussian_add e (f R) (f W)
    (fun i => hr _ ((Fintype.equivFin S).symm i).property)
    (fun i => hw _ ((Fintype.equivFin S).symm i).property)
  rw [show (fun i => f R i + f W i) = f V from funext fun i =>
    he _ ((Fintype.equivFin S).symm i).property] at hh
  exact hh

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (b : Heats)
    {δ u : ℝ}

local notation "B" => weak d w j
local notation "A" => weak d w (!j)
local notation "H" => parts d w (!j)
local notation "U" => parts d w j
local notation "a" => dA k v b
local notation "V" => WeakNoise.variance k v b
local notation "L" => unused d w j k v b
local notation "M" => route d w j a u

def totalProfile (i : d.Index) :=
  if tag d w i = (true,true) then VE v b else VA k v b (weakProfile d k v b i)

instance unused_probability : IsProbabilityMeasure (L) := by unfold unused; infer_instance

instance before_probability : IsProbabilityMeasure (before d w j k v b) := by
  unfold before
  infer_instance

instance after_probability : IsProbabilityMeasure (after d w j k v b) := by
  unfold after
  infer_instance

theorem before_add (hv : Valid v δ) (hf : Fits b v.g) (hu : u^2 = v.g) :
    MeasurePreserving (fun z => M z.1 + z.2) ((before d w j k v b).prod L)
      ((normal (Fintype.card A) (VB k v b)).prod (LowAxes.block U (totalProfile d w k v b))) := by
  have hB (i : d.Index) : 0 ≤ usedB k v (c i.1.val) := by
    have := k.θ_nonneg
    have := hv.hg
    have := main_pos v hv
    unfold usedB
    positivity
  have hH (i : d.Index) : 0 ≤ usedHigh d w k v b i := by
    have hg := hv.hg.le
    unfold usedHigh
    split
    · have h := mul_le_mul_of_nonneg_left (x_le v hv) (sq_nonneg (dE v b))
      exact mul_nonneg hg (by linarith only [h, dE_bound v b hv, hv.hg', (ell_bounds b).1])
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) hg)
        (zero_le_one.trans (weakProfile_le d k v b hv i))
  have hs := spare_nonneg d w k v b hv hf
  have h₁ := block_add A (fun i => usedB k v (c i.1.val))
    (fun i => leftB k v b (c i.1.val)) (fun _ => VB k v b)
    (fun i _ => hB i) (fun i _ => (hs i).1) (fun _ _ => splitB k v b _)
  rw [LowAxes.block_normal _ _ (q := VB k v b) (fun _ _ => rfl)] at h₁
  have h₂ := block_add U (usedHigh d w k v b) (spareHigh d w k v b) (totalProfile d w k v b)
    (fun i _ => hH i) (fun i _ => (hs i).2) (by
      intro i _
      unfold usedHigh spareHigh totalProfile
      split
      · exact splitE v b
      · exact splitA k v b _)
  have he := ((h₁.prod h₂).comp (regroup_law _ _ _ _)).comp
    ((before_law d w j k v b hv hu).prod (MeasurePreserving.id L))
  exact he

theorem after_add (hv : Valid v δ) (hf : Fits b v.g) (hu : u^2 = v.g) :
    MeasurePreserving (fun z => M z.1 + z.2) ((after d w j k v b).prod L)
      ((LowAxes.block A (weakProfile d k v b)).prod (LowAxes.block U (targetHigh d w k v b))) := by
  have hB (i : d.Index) : leftB k v b (c i.1.val) ≤ weakProfile d k v b i := by
    rw [weakProfile,← restoreB k v b hv hu (s_c i.1.val).2.2]
    have := b.ell_pos
    exact le_add_of_nonneg_left (by positivity)
  have hH (i : d.Index) : spareHigh d w k v b i ≤ targetHigh d w k v b i := by
    unfold spareHigh targetHigh
    split
    · rw [← restoreE v b hv hu]
      have := b.ell_pos
      exact le_add_of_nonneg_left (by positivity)
    · rw [← restoreA k v b hu]
      exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (WeakNoise.positive k v b hv).le)
  have hs := spare_nonneg d w k v b hv hf
  have h₁ := block_add A (fun i => weakProfile d k v b i - leftB k v b (c i.1.val))
    (fun i => leftB k v b (c i.1.val)) (weakProfile d k v b)
    (fun i _ => sub_nonneg.mpr (hB i)) (fun i _ => (hs i).1) (fun _ _ => sub_add_cancel _ _)
  have h₂ := block_add U (fun i => targetHigh d w k v b i - spareHigh d w k v b i)
    (spareHigh d w k v b) (targetHigh d w k v b)
    (fun i _ => sub_nonneg.mpr (hH i)) (fun i _ => (hs i).2) (fun _ _ => sub_add_cancel _ _)
  have he := ((h₁.prod h₂).comp (regroup_law _ _ _ _)).comp
    ((after_law d w j k v b hv hu).prod (MeasurePreserving.id L))
  exact he

end Six.CrossWeak
