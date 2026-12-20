import Six.HighOutputFacts
import Six.OutputSecondBind
import Six.OutputSecondMixtureView
import Six.OutputSecondSharedPhysical
import Six.OutputAxesSeeded
import Six.OutputAxesInnovation
import Six.OutputAxesJoint

/-! The retained readings of the interfering word determine the
posterior of its private finite symbol. The private Gaussian survives
independently, so both label charges use the measured table. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel GaussianInputs FrameLabel TerminalRows Comparison FrameClean PilotCharge
  MeasureTheory InformationTheory PhasePrice Real ProbabilityTheory FrameBridge Canonical
open scoped ENNReal ProbabilityTheory Classical

variable {n : ℕ} {k : Constants} {v : Reference} {t : Scales k v}
    {P Q : Space n →ₗ[ℝ] Space n} {x y : Word n}
    {d : Planes.Decomposition P Q} {j : Bool}
    (T : Table t x d (width k v.g) (!j)) (U : Table t y d (width k v.g) j)
    (a : ℝ) (f : Frame) (i z : Row) (u : ℝ)
    (hv : Valid v (1/100)) (h : Facts T U a f i z u)

local notation "ww" => width k v.g
local notation "F" => design d ww (!j) x v
local notation "G" => design d ww j y v
local notation "S" => activeSet y d ww j v
local notation "b" => MeanDegrade.count d ww j
local notation "m" => dimA x d ww (!j) v
local notation "l" => dimL x d ww (!j) v
local notation "p" => Fintype.card (parts d ww (!j))
local notation "R" => primeArrange y d ww j v
local notation "D" => OutputError.d v.g
local notation "μ" => sample y k G U.s h.right S b
local notation "Ω" => State y G S b
local notation "O" => observed x y d ww j v k
local notation "C" => data y k G U.s S R D t.ξ
local notation "L" => label y G S b
local notation "I" => letter y G S b
local notation "Z" => privateNoise y G S b
local notation "CN" => (fun ω : Ω => (C ω,L ω))
local notation "J" => primeSplit x y d ww j v
local notation "X" => (Prod.fst ∘ cleanSplit x d ww j v ∘ O)
local notation "X₀" => (Prod.fst ∘ J ∘ O)
local notation "Y₀" => (Prod.snd ∘ J ∘ O)
local notation "H" => restSplit d ww j
local notation "M₀" => (fun l₀ => Prod.fst ((H) (tagMean x k F T.s l₀)))
local notation "Δ" => increment (j := j) T a μ C O M₀
local notation "bb" => blocks x y d ww j v
local notation "ν" => Measure.prod x.p.dist (normal l k.θ)
local notation "K" => OutputError.scoreRate (k.θ+u) t.ξ k.res

include hv in
set_option maxHeartbeats 450000 in
theorem physical_posterior :
    mi μ O CN ≠ ∞ ∧
    MeasurePreserving (fun ω => ((L ω,I ω),Z ω)) μ
      ((tableLaw y k G U.s U.hw U.hp).prod (stdGaussian (Space (G).dimV))) ∧
    (MemLp Y₀ 2 μ → conditionalKL μ Y₀ (fun ω => (CN ω,X₀ ω)) 1 ≠ ∞ →
      conditionalH μ Y₀ (fun ω => (CN ω,X₀ ω)) 1 = givenLabel y d ww j v U) := by
  have hc := data_meas y k G U.s h.right S R D t.ξ
  have hl := label_meas y G S b
  have ho := observed_meas x y d ww j v k
  have hi := Canonical.letter_meas y G S b
  have hz := private_meas y G S b
  have ht := label_law y k G U.s h.right S b
  have he : X₀ = first y k G S R := funext fun ω =>
    congrArg Prod.fst (observed_prime x y d ww j v k ω)
  have he' (ω) : Y₀ ω = (G).symbol (I ω) + Z ω :=
    congrArg Prod.snd (observed_prime x y d ww j v k ω)
  have hd := OutputError.d_pos hv.hg
  have hθ : k.θ < 1 := by linarith only [h.hθ]
  obtain ⟨W,M,hW,hI,hM,hM',hX⟩ :=
    Canonical.innovation y k G U.s h.right S R D t.ξ hθ hd
  have hI' : IndepFun W CN μ := hI.comp measurable_id measurable_fst.fst
  have hp := posterior y k G U.s h.right S R D t.ξ
  rw [← he] at hp hX
  have hα : 0 < OutputError.v₀ k.θ D :=
    inv_pos.mpr (add_pos (one_div_pos.mpr (sub_pos.mpr hθ)) (one_div_pos.mpr hd))
  obtain ⟨h₁,h₂,_,_,h₃⟩ := mixture_view y k G U.s U.hw U.hp μ J
    hc hl ho hi hz ht.map_eq hp hM hM' hW hI' hα hX he'
  exact ⟨h₁,h₂,h₃⟩

include h in
private theorem mean_facts :
    Measurable M₀ ∧ MemLp (M₀ ∘ Prod.fst) 2 (tableLaw x k F T.s T.hw T.hp) := by
  have hm := tagMean_meas x k F T.s h.left
  have hu : Measurable M₀ := ((H).measurable.comp hm).fst
  refine ⟨hu,MemLp.of_bound (hu.comp measurable_fst).aestronglyMeasurable
    ‖(F).symbol‖ (ae_of_all _ fun ω => ?_)⟩
  have hh := restSplit_norm d ww j (tagMean x k F T.s ω.1)
  have h₀ := MeanDegrade.tagMean_bound x k F T.s ω.1
  refine le_trans ?_ h₀
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hh

include hv in
set_option maxHeartbeats 550000 in
theorem paid_remainder
    (hrotate : MemLp X 2 μ → conditionalKL μ X CN 1 ≠ ∞ →
      conditionalH μ X CN 1 - conditionalH μ X₀ CN 1 ≤ OutputError.rotation k v f z) :
    mi μ O C ≠ ∞ ∧
    restEntropy («r» := p) («l» := l) («m» := m) bb μ ν k a Prod.fst Prod.snd O C +
      2 * (mi μ O C).toReal ≤
      T.info + (Frames.count d ww (!j) j : ℝ) * log v.g +
      (cleanHigh y d ww j v - givenLabel y d ww j v U) +
      shared T U a + Δ + OutputError.rotation k v f z := by
  have hc := data_meas y k G U.s h.right S R D t.ξ
  have ho := clean_output x y d ww j v k U.s h.right t.θ_pos
  obtain ⟨hi,hj,hclean⟩ := physical_posterior T U a f i z u hv h
  have he (ω) : Y₀ ω = (G).symbol (I ω) + Z ω :=
    congrArg Prod.snd (observed_prime x y d ww j v k ω)
  have hshared := physical_shared T U a μ hv.hg h.ha hj he
  obtain ⟨hm,hm'⟩ := mean_facts T U a f i z u h
  exact physical_remainder T U a μ hv.hg h.ha ho hc (label_meas y G S b) hm hm' hi
    hclean hshared hrotate

end Six.OutputSecond
