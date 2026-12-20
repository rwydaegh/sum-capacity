import Six.EntranceRealRows
import Six.EntranceRealInitial

/-! Initial divergence at the two original labels. The shared block
gives the joint residual divergence. The private block is charged by
its conditional variance, integrated against the same posterior law. -/

noncomputable section
namespace Six.EntranceReal.Classes

open MeasureTheory HeatBlocks FineDiagonal Letters Letters.Entropy
  Letters.ShiftLaw Comparison Comparison.TwoRows Finset Label
open scoped RealInnerProductSpace Classical

variable {ι κ E Ω : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] (a : Classes ι κ E Ω)
    (k : Constants) (v : Reference) (b : Heats)
    (m : Smoothing k b) {δ : ℝ} (hv : Valid v δ)

def shared : Finset κ := univ.filter (fun j => a.row j = true)

def privateEnergy (w : Ω) :=
  ∑ j ∈ a.sharedᶜ, energy a.e (a.q w) (a.X w) j

def privateCost := ∫ w, a.privateEnergy w ∂a.μ

theorem private_integrable : Integrable a.privateEnergy a.μ := by
  let := a.prob
  let y (p : ι → ℝ) (i : ι) := a.x i - ∑ j, p j • a.x j
  have hc (i : ι) : Continuous (fun p => y p i) := by
    unfold y
    fun_prop
  refine integrable_finsetSum _ fun j _ => ?_
  let f (p : ι → ℝ) := ∑ i, p i * ⟪a.e j, y p i⟫ ^ 2
  have hf : Continuous f := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul ((continuous_const.inner (hc i)).pow 2)
  exact integrable_posterior a.μ a.q a.hq hf.continuousOn

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def sharedCost := cost a.e (a.Q v) a.μ a.q
    (fun w => center (a.q w) (mask a.e a.x a.shared)) (fun _ => v.g)

include hv m in
theorem initial_cost : a.coarse k v b 1 ≤ a.sharedCost v + a.privateCost/(v.g*(1-k.θ)) := by
  let := a.prob
  have hi := regular_refined a.e (a.Q v) a.μ a.q a.q (mask a.e a.x a.shared)
    a.hq a.hq (fun _ => v.g)
  have he : a.S k v b 1 = fun j => if j ∈ a.shared then v.g else v.g*(1-k.θ) := by
    ext j
    simp [S,variance_one,shared,initial]
  have hQ (j : κ) (hj : j ∈ a.sharedᶜ) : a.Q v j = 0 := by
    have hh := mem_compl.mp hj
    simp [shared] at hh
    simp [Q,offset,hh]
  unfold coarse sharedCost privateCost cost
  erw [← integral_div, ← integral_add hi (a.private_integrable.div_const _)]
  refine integral_mono (a.regular_coarse v _)
    (hi.add (a.private_integrable.div_const _)) fun w => ?_
  rw [he]
  exact initial_split a.e (a.q w) a.x (a.Q v) a.shared
    (mul_pos hv.hg (by linarith only [m.pilot_small] : 0 < 1-k.θ)) hv.hg hQ

include hv m in
theorem initial_le (i : Row) (hs : a.sharedCost v ≤ i.Dstar) (hp : a.privateCost ≤ i.eB) :
    a.coarse k v b 1 ≤ initialLoss k v i :=
  (a.initial_cost k v b m hv).trans (add_le_add hs (div_le_div_of_nonneg_right hp
    (mul_nonneg hv.hg.le (sub_nonneg.mpr k.θ_le))))

end Six.EntranceReal.Classes
