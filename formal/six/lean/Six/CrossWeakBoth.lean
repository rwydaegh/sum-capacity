import Six.CrossWeakJoint
import Six.CrossWeakOptimal
import Six.CrossWeakSource
import Six.CrossWeakTrials
import Six.DirectSimChange

noncomputable section

/-! # The pair used in the cross replacement comes from the same
two readings as the own observation at the preceding heat. -/

namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs WeakTransport LowTransport
  WeakNoise Comparison DirectSim FrameLabel Frames FrameCov FrameBridge TerminalRows
open scoped Classical RealInnerProductSpace

variable {l m : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → Space l} {W Y : Ω → Space m}
    {q r H : ℝ} (t s : ℝ)

set_option maxHeartbeats 450000 in
theorem at_half (hz : Measurable Z) (hw : Measurable W) (hy : Measurable Y)
    (hi : Integrable (fun ω => ‖Z ω‖^2) μ)
    (hj : Integrable (fun ω => ‖Y ω - W ω‖^2) μ)
    (hp : Partner (heatLaw s (observation μ Z Y t).snd) r H) (q : ℝ) :
    PairPlan (observation (observation μ Z W t) Prod.fst Prod.snd s)
      ((normal l q).prod (normal m r)) (minimum (observation μ Z Y t) q)
      (2 * ((∫ ω, ‖Y ω - W ω‖^2 ∂μ) + H)) := by
  let ρ := μ.prod (normal m t)
  have hf : MeasurePreserving Prod.fst ρ μ := measurePreserving_fst
  have he : (observation μ Z Y t).snd = ρ.map (heated Y) := by
    exact Measure.snd_map_prodMk (hz.comp measurable_fst) (heated_measurable hy)
  rw [he] at hp
  have hd : (fun z : Ω × Space m => ‖heated W z - heated Y z‖^2) =
      fun z => ‖Y z.1 - W z.1‖^2 := by
    funext z
    rw [heated,heated,add_sub_add_right_eq_sub,norm_sub_rev]
  have hc : Integrable (fun z => ‖heated W z - heated Y z‖^2) ρ := by
    rw [hd]
    exact hj.comp_fst _
  have h := optimal_pair s (hz.comp hf.measurable) (heated_measurable hw) (heated_measurable hy)
    (hf.integrable_comp_of_integrable hi) hc hp q
  rw [observation_law s (hz.comp hf.measurable) (heated_measurable hw), hd] at h
  erw [hf.hasLaw.integral_comp hj.aestronglyMeasurable] at h
  exact h

theorem PairPlan.mono {P Q : Measure (Space l × Space m)} {K L K' L' : ℝ}
    (h : PairPlan P Q K L) (hk : K ≤ K') (hl : L ≤ L') : PairPlan P Q K' L' := by
  cases h with
  | intro ν F G hf hg hi hj hc hd =>
    exact PairPlan.intro ν F G hf hg hi hj (hc.trans hk) (hd.trans hl)

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference) (b : Heats)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) {δ : ℝ}

local notation "w" => width k v.g
local notation "T" => parts d w (!j)
local notation "B" => weak d w j
local notation "X" => own x y j
local notation "a" => dA k v b
local notation "c₀" => dE v b
local notation "t₀" => (b.d/2)

set_option maxHeartbeats 450000 in
theorem input_plan (hv : Valid v δ) (hf : Fits b v.g) (i z : Row) {K : ℝ}
    {Z : Ω → Space (Fintype.card B)} {W Y : Ω → Space (Fintype.card T)}
    (hz : Measurable Z) (hw : Measurable W) (hy : Measurable Y)
    (hi : Integrable (fun ω => ‖Z ω‖^2) μ)
    (hj : Integrable (fun ω => ‖Y ω - W ω‖^2) μ)
    (hc : (∫ ω, ‖Y ω - W ω‖^2 ∂μ) ≤ t₀*K*v.g*(residual v i z+k.θ*(common x y k v d).B))
    (hh : observation μ Z W t₀ = (target d w j X v k b a c₀ b.d).fst)
    (hT : i.T = minimum (observation μ Z Y t₀) (v.t + WeakNoise.variance k v b))
    (hp : Partner (heatLaw (added b) (observation μ Z Y t₀).snd)
      (3 * Real.exp 1 * b.ell) (9 * i.G)) :
    PairPlan (source x y k v b d j) (after d w j k v b)
      i.T (2 * (t₀*K*v.g*(residual v i z+k.θ*(common x y k v d).B) + 9 * i.G)) := by
  have h := at_half t₀ (added b) hz hw hy hi hj hp (v.t + WeakNoise.variance k v b)
  rw [hh, source_eq x y k v b d j hv hf, ← hT] at h
  exact h.mono le_rfl (by linarith only [hc])

end Six.CrossWeak

/-!
# Interference comparison from the first trial and the high marginal

Here j indexes the interfering sender and z is its measured row.
Only the joint law of its weak and corrected high readings is needed.
-/

namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel DirectSim
  Comparison Frames FrameCov FrameBridge HeatBlocks WeakNoise TerminalRows
open scoped Classical RealInnerProductSpace

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference) (b : Heats)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a u : ℝ) (i z : Row) {δ K : ℝ}

local notation "w" => width k v.g
local notation "T" => parts d w (!j)
local notation "B" => weak d w j
local notation "X" => own x y (!j)
local notation "Y" => own x y j
local notation "f" => common x y k v d
local notation "s" => (b.d/2)
local notation "V" => WeakNoise.variance k v b
local notation "R" => supplement d w (!j) k v b
local notation "G" => processHigh d w (!j) k v b
local notation "I" => source x y k v b d j
local notation "Z₀" => target d w (!j) X v k b (dA k v b) (dE v b) s

theorem fits_of_margin (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s) : Fits b v.g := by
  have hd : 0 < b.D := by linarith only [b.H_pos,b.D_ge]
  have hs : v.g * (b.D+19) < b.D+5 := by
    linarith only [mul_lt_mul_of_pos_right hv.hg' (show 0 < b.D+19 by positivity),hd]
  exact ⟨lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_left hs hv.hg]) hg,
    lt_of_lt_of_le (by linarith only [mul_pos hv.hg hd,hv.hg]) hg⟩

set_option maxHeartbeats 450000 in
theorem source_plan (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    {τ : Measure (Space (Fintype.card B) × Space (Fintype.card T))}
    (h : HighShared.First d w j Y v k b f z i K τ)
    (hmin : z.T = minimum τ (v.t+V))
    (hp : Partner (heatLaw (added b) τ.snd) (3 * Real.exp 1 * b.ell) (9 * z.G)) :
    PairPlan I (after d w j k v b) z.T (2 * (ownCost k v b f z i K + 9 * z.G)) := by
  have hf := fits_of_margin v b hv hg
  have hn : dE v b ^ 2 * (v.g*v.r) ≤ s := by
    linarith only [mul_le_mul_of_nonneg_left (x_le v hv) (sq_nonneg (dE v b)),
      dE_bound v b hv,hf.2,hv.hg]
  cases h with
  | intro hz hx hy hu hi hc hs he hcost =>
    have hh := DirectSim.input_observation d w j Y v k b hn hz hx hu hs
    rw [← he] at hmin hp
    exact input_plan x y k v b d j hv hf z i hz hx hy hi hc hcost hh hmin hp

set_option maxHeartbeats 450000 in
theorem compare_other (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    (ha : a^2 = v.g) (hu : u^2 = v.g) (hc : Capped v.g 8 x y)
    (hD : z.D = D x y k v d j a)
    {τ : Measure (Space (Fintype.card B) × Space (Fintype.card T))}
    (h : HighShared.First d w j Y v k b f z i K τ)
    (hmin : z.T = minimum τ (v.t+V))
    (hp : Partner (heatLaw (added b) τ.snd) (3 * Real.exp 1 * b.ell) (9 * z.G)) :
    Move (WeakNoise.read (received x y k v d (!j) u) R G (extra v V))
      (Z₀).fst (crossCost k v b f i z K) := by
  have hT := (nonnegative τ (v.t+V)).trans_eq hmin.symm
  have hplan := source_plan x y k v b d j i z hv hg h hmin hp
  cases hplan with
  | intro ρ U W h₁ h₂ hi hj hm hn =>
    refine (joint x y k v b d j a u hv (fits_of_margin v b hv hg) ha hu hc i z
      hD hT h₁ h₂ hi hj).mono ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left hm (by positivity))
      (mul_le_mul_of_nonneg_left hn (by norm_num)))) (by norm_num)

end Six.CrossWeak

/-! # Supplying both comparisons from the two first trials -/

namespace Six.CrossWeak

open Letters.Channel GaussianInputs MeasureTheory ProbabilityTheory Comparison DirectSim
  FrameBridge FrameLabel FrameCov WeakTransport WeakNoise TerminalRows CostLow
open scoped Classical

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference) (b : Heats)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) (a u : ℝ) (i z : Row) {δ K r : ℝ}

local notation "w" => width k v.g
local notation "f" => common x y k v d
local notation "s" => (b.d/2)
local notation "V" => WeakNoise.variance k v b
local notation "X" => own x y (!j)
local notation "Y" => own x y j

set_option maxHeartbeats 450000 in
/-- Receiver !j uses sender j's high marginal partner. The second weak
transport is needed only through its minimum and its defining law. -/
theorem both (hv : Valid v δ) (hg : 3*v.g*(b.D+5) ≤ s)
    (ha : a^2 = v.g) (hu : u^2 = v.g) (hc : Capped v.g 8 x y)
    (hD : z.D = D x y k v d j a)
    {τ : Measure (Space (Fintype.card (weak d w (!j))) ×
      Space (Fintype.card (parts d w (!(!j)))))}
    {σ : Measure (Space (Fintype.card (weak d w j)) ×
      Space (Fintype.card (parts d w (!j))))}
    (h₁ : HighShared.First d w (!j) X v k b f i z K τ)
    (h₂ : HighShared.First d w j Y v k b f z i K σ)
    (hmin : i.T = minimum τ (v.t+V)) (hmin' : z.T = minimum σ (v.t+V))
    (hp : Partner (heatLaw (added b) σ.snd) (3 * Real.exp 1 * b.ell) (9 * z.G))
    (hK : 0 ≤ K) (hfit : K+(b.D-1)/(1-(k.θ+r))+(1+v.g*v.r)*k.res ≤ k.low)
    (hweak : 2*(1+k.ε⁻¹)*(1+(b.D+19)/s)*price b K ≤ k.weak)
    (hel : i.EL = v.g*(1+v.p)*allowance v k f i z) :
    Trials x y k v d (!j) u b f i z r (observedLow X d w (!j) v (b.D+4) 1) := by
  have hm := compare_other x y k v b d j a u i z hv hg ha hu hc hD h₂ hmin' hp
  have ht := (nonnegative σ (v.t+V)).trans_eq hmin'.symm
  exact trials_of_move x y k v b d (!j) u i z hv hg h₁ hm hK hfit hweak ht hmin hel

end Six.CrossWeak
