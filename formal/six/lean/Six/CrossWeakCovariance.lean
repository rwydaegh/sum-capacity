import Six.CrossWeakGaussian

/-! # The two diagonal Gaussian images before and after the replacement -/

noncomputable section
namespace Six.CrossWeak

open Letters.Channel GaussianInputs Finset Frames Comparison Real DirectSim
  FrameLabel MeasureTheory ProbabilityTheory HeatBlocks FineRotation
open scoped Classical RealInnerProductSpace

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (b : Heats)
    {δ u : ℝ}

local notation "B" => weak d w j
local notation "A" => weak d w (!j)
local notation "H" => parts d w (!j)
local notation "U" => parts d w j
local notation "a" => dA k v b
local notation "e" => dE v b
local notation "V" => WeakNoise.variance k v b
local notation "t" => b.d/2

def weakProfile (i : d.Index) := V - v.s * s i.1.val ^ 2

def sourceHigh (i : d.Index) :=
  if tag d w i = (true,true) then b.d - e^2 * (v.g * v.r) + added b
  else b.d + a^2 * k.θ + added b

def usedHigh (i : d.Index) :=
  if tag d w i = (true,true) then usedE v b else usedA k v b (weakProfile d k v b i)

def spareHigh (i : d.Index) :=
  if tag d w i = (true,true) then leftE v b else leftA k v b

def targetHigh (i : d.Index) :=
  if tag d w i = (true,true) then t - e^2 * (v.g * v.r) else t + a^2 * k.θ

def before := (LowAxes.block B (weakProfile d k v b)).prod
  (LowAxes.block H (sourceHigh d w k v b))

def after := (normal (Fintype.card B) (v.t + V)).prod
  (normal (Fintype.card H) (3 * exp 1 * b.ell))

def unused := (LowAxes.block A (fun i => leftB k v b (c i.1.val))).prod
  (LowAxes.block U (spareHigh d w k v b))

theorem weakProfile_le (hv : Valid v δ) (i : d.Index) : 1 ≤ weakProfile d k v b i := by
  apply weak_floor k v b hv
  linarith only [(s_c i.1.val).2.2,sq_nonneg (c i.1.val)]

theorem spare_nonneg (hv : Valid v δ) (hf : Fits b v.g) (i : d.Index) :
    0 ≤ leftB k v b (c i.1.val) ∧ 0 ≤ spareHigh d w k v b i := by
  have hc : c i.1.val ^ 2 ≤ 1 := by linarith only [(s_c i.1.val).2.2,sq_nonneg (s i.1.val)]
  exact ⟨le_trans (by linarith only [b.D_ge,b.H_pos]) (leftB_floor k v b hv hc),
    ite_nonneg (leftE_pos v b hv hf).le (leftA_pos k v b hv hf).le⟩

theorem before_law (hv : Valid v δ) (hu : u^2 = v.g) :
    MeasurePreserving (route d w j a u) (before d w j k v b)
      ((LowAxes.block A (fun i => usedB k v (c i.1.val))).prod
        (LowAxes.block U (usedHigh d w k v b))) := by
  have hp := route_gaussian d w j a u (weakProfile d k v b)
    (sourceHigh d w k v b) (dA_pos k v b hv)
  have he : LowAxes.block A (crossB d a u (sourceHigh d w k v b)) =
      LowAxes.block A (fun i => usedB k v (c i.1.val)) := by
    refine LowAxes.block_congr _ fun i hi => ?_
    have ht : tag d w i ≠ (true,true) := by rw [(mem_filter.mp hi).2]; cases j <;> decide
    rw [crossB,sourceHigh,ite_eq_right ht]
    exact formB k v b hv hu _
  have hh : LowAxes.block U (crossH d w a u (weakProfile d k v b)
      (sourceHigh d w k v b)) = LowAxes.block U (usedHigh d w k v b) := by
    refine LowAxes.block_congr _ fun i _ => ?_
    by_cases h : tag d w i = (true,true)
    · rw [crossH,ite_eq_left h,sourceHigh,ite_eq_left h,usedHigh,ite_eq_left h]
      exact formE v b hu
    · rw [crossH,ite_eq_right h,usedHigh,ite_eq_right h]
      exact formA k v b hu _
  rw [he,hh] at hp
  exact hp

theorem after_law (hv : Valid v δ) (hu : u^2 = v.g) :
    MeasurePreserving (route d w j a u) (after d w j k v b)
      ((LowAxes.block A (fun i => weakProfile d k v b i - leftB k v b (c i.1.val))).prod
        (LowAxes.block U (fun i => targetHigh d w k v b i - spareHigh d w k v b i))) := by
  have hp := route_gaussian d w j a u (fun _ => v.t + V)
    (fun _ => 3 * exp 1 * b.ell) (dA_pos k v b hv)
  have he : LowAxes.block A (crossB d a u (fun _ => 3 * exp 1 * b.ell)) =
      LowAxes.block A (fun i => weakProfile d k v b i - leftB k v b (c i.1.val)) := by
    refine LowAxes.block_congr _ fun i _ => ?_
    exact eq_sub_of_add_eq (restoreB k v b hv hu (s_c i.1.val).2.2)
  have hh : LowAxes.block U (crossH d w a u (fun _ => v.t + V)
      (fun _ => 3 * exp 1 * b.ell)) =
      LowAxes.block U (fun i => targetHigh d w k v b i - spareHigh d w k v b i) := by
    refine LowAxes.block_congr _ fun i _ => ?_
    unfold crossH targetHigh spareHigh
    split
    · exact eq_sub_of_add_eq (restoreE v b hv hu)
    · exact eq_sub_of_add_eq (restoreA k v b hu)
  rw [he,hh,LowAxes.block_normal _ _ (q := v.t+V) (fun _ _ => rfl),
    LowAxes.block_normal _ _ (q := 3 * exp 1 * b.ell) (fun _ _ => rfl)] at hp
  exact hp

end Six.CrossWeak
