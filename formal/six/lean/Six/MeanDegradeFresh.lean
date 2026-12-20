import Six.MeanDegradeBridge

/-! Move the independent weak and common pilot noises to the outside
of the experiment. The additional noise in the high observation is
sampled separately. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real FrameBridge Frames
  Comparison SyncJoin HeatBlocks
open scoped ENNReal

section Move
variable {Ω α β γ δ : Type} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure α} [IsProbabilityMeasure ν] {σ : Measure β} [IsProbabilityMeasure σ]
    (η : Measure γ) [IsProbabilityMeasure η]
    {B : Ω → α} {Z : Ω → β} {f : (α × γ) × β → δ}

theorem fresh (h : MeasurePreserving (fun z => (B z,Z z)) μ (ν.prod σ))
    (hf : Measurable f) :
    (μ.prod η).map (fun z => f ((B z.1,z.2),Z z.1)) =
      ((μ.prod η).prod σ).map (fun z => f ((B z.1.1,z.1.2),z.2)) := by
  have hp : MeasurePreserving B μ ν := measurePreserving_fst.comp h
  have ha := (hp.prod (MeasurePreserving.id η)).prod (MeasurePreserving.id σ)
  have he : MeasurePreserving (fun z : (α × β) × γ => ((z.1.1,z.2),z.1.2))
      ((ν.prod σ).prod η) ((ν.prod η).prod σ) :=
    ((measurePreserving_prodAssoc ν η σ).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id ν).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc ν σ η))
  have hb := he.comp (h.prod (MeasurePreserving.id η))
  exact ((hf.measurePreserving _).comp hb).map_eq.trans
    ((hf.measurePreserving _).comp ha).map_eq.symm

end Move

variable {a l r : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Ω → Space a} {L : Ω → Space l} {Y : Ω → Space r}

theorem joined_blur {α : Type} [MeasurableSpace α] {X : Ω → α}
    (hx : Measurable X) (ha : Measurable A) {g : ℝ} (hg : 0 ≤ g)
    {S : Fin a → ℝ} (hs : ∀ i, 0 ≤ S i) :
    heated (axes a) (extend μ X A g) S =
      (μ.prod (gaussian (axes a) (fun i => g + S i))).map (fun z => (A z.1 + z.2,X z.1)) := by
  let G := normal a g
  let H := gaussian (axes a) S
  have hm := extend_meas hx ha
  have hh := FineBlock.gaussian_add (axes a) (fun _ => g) S (fun _ => hg) hs
  rw [FineBlock.gaussian_const] at hh
  have hp := ((MeasurePreserving.id μ).prod hh).comp (measurePreserving_prodAssoc μ G H)
  have he := Measure.map_prod_map (μ.prod G) H hm measurable_id
  rw [Measure.map_id] at he
  have hr : Measurable (fun z : (Space a × α) × Space a => (z.1.1+z.2,z.1.2)) :=
    (measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd
  rw [heated,FineBlock.blur,extend,he,Measure.map_map hr (hm.prodMap measurable_id),
    ← hp.map_eq,Measure.map_map hm hp.measurable]
  congr 1
  funext z
  exact Prod.ext (add_assoc _ _ _) rfl

def gather (A : Ω → Space a) (L : Ω → Space l) (Y : Ω → Space r) (z : Ω) :=
  (A z,L z,Y z)

theorem gather_meas (ha : Measurable A) (hl : Measurable L) (hy : Measurable Y) :
    Measurable (gather A L Y) := ha.prodMk (hl.prodMk hy)

section Frame
variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (b : Heats)
    {D : Ω → Space (count d w j)} {Z : Ω → Space (count d w j)} {N : Ω → Space l}

local notation "c" => count d w j
local notation "S" => increment d w j k v b
local notation "G" => gaussian (axes c) (fun i => v.g+(S) i)
local notation "H" => normal l (v.g*(1-k.θ))
local notation "R" => normal r b.d
local notation "W" => side Y

theorem after_draw {δ : ℝ} (hv : Valid v δ)
    (ha : Measurable D) (hl : Measurable L) (hy : Measurable Y)
    (hw : MeasurePreserving (fun z => (gather D L Y z,N z,Z z)) μ
      ((μ.map (gather D L Y)).prod ((H).prod G))) :
    (μ.prod R).map (fun z => (D z.1 + Z z.1,L z.1 + N z.1,W z)) =
      afterLaw d w j k v b μ D L Y := by
  let : IsProbabilityMeasure (μ.map (gather D L Y)) :=
    (Measure.isProbabilityMeasure_map_iff (gather_meas ha hl hy).aemeasurable).mpr inferInstance
  let f (z : ((Space c × Space l × Space r) × Space r) × Space l × Space c) :=
    (z.1.1.1 + z.2.2,z.1.1.2.1 + z.2.1,z.1.1.2.2 + z.1.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hp := fresh R (B := gather D L Y) (Z := fun z => (N z,Z z)) hw hf
  let M := (μ.prod R).prod H
  let K (z : (Ω × Space r) × Space l) := (L z.1.1 + z.2,W z.1)
  let C (z : (Ω × Space r) × Space l) := D z.1.1
  have hk : Measurable K :=
    ((hl.comp measurable_fst.fst).add measurable_snd).prodMk ((side_meas hy).comp measurable_fst)
  have hc : Measurable C := ha.comp measurable_fst.fst
  change _ = heated (axes c) (extend M K C v.g) S
  rw [joined_blur M hk hc hv.hg.le (increment_nonneg d w j k v b hv)]
  refine hp.trans ?_
  have h := (measurePreserving_prodAssoc (μ.prod R) H G).symm MeasurableEquiv.prodAssoc
  exact ((extend_meas hk hc).measurePreserving _ |>.comp h).map_eq

end Frame
end Six.MeanDegrade
