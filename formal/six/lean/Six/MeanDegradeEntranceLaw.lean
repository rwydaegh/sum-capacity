import Six.MeanDegradeObserve

/-! Initial heating for the synchronized reading. The simultaneous
law of the two sender inputs is the product of the pilot experiment
and the Gaussian coupling on the opposite sender. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs Real SyncJoin HeatBlocks
  Comparison FrameBridge PhasePrice
open scoped ENNReal

variable {n l p r : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (k : Constants) (v : Reference) (b : Heats)
    (e : Fin (count d w j) ⊕ Fin l ≃ Fin p)
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (F : Ω → Space (p+r)) (B : Ξ → Space (count d w j) × Space l) (W : Ξ → Space r)
    (R : Ξ → Space l × Space (count d w j))

local notation "a" => count d w j
local notation "C" => beforePair e (r := r) F B
local notation "Y" => alongside (p := p) F W
local notation "M" => μ.prod ν
local notation "A" => Prod.fst ∘ C
local notation "L" => Prod.snd ∘ C
local notation "G" => gaussian (axes a) (fun i => v.g+increment d w j k v b i)
local notation "H" => normal l (v.g*(1-k.θ))
local notation "ρ" => Measure.prod H G

def exposed (o : Observation) := initial d w j k v b M A L Y o

variable (s : Setup p r) (Z : Ξ → Space (p+r)) (N : Ξ → Space p) (q : Fin p → ℝ)

local notation "D" => fstMap p r ∘ F ∘ (Prod.fst : Ω × Ξ → Ω)
local notation "E" => s.displacement ∘ Z ∘ (Prod.snd : Ω × Ξ → Ξ)
local notation "V" => N ∘ (Prod.snd : Ω × Ξ → Ξ)
local notation "O" => exposed d w j k v b e μ ν F B W

theorem entrance_law {δ : ℝ} (hv : Valid v δ) (hfresh : k.θ < 1)
    (hf : Measurable F) (hb : Measurable B) (hw : Measurable W)
    (hi : MemLp F 2 μ) (hj : MemLp B 2 ν)
    (hd : s.d = b.d)
    (hz : ∀ z, √s.q • sndMap p r (Z z) = W z)
    (hn : ∀ z, split e (s.displacement (Z z)+N z) = B z + (R z).swap)
    (hr : MeasurePreserving (fun z => ((B z,W z),R z)) ν
      ((ν.map (fun z => (B z,W z))).prod ρ))
    (hσ : MeasurePreserving (split e) (gaussian (axes p) (fun i => s.P i + q i))
      ((normal a (newVariance k v b)).prod (normal l (KL v.g v.p + k.θ))))
    (f : Frame) (hB : f.B = Frames.B d w) (o : Observation) :
    Start k v f (O o) ∧ s.beforeKL μ ν F Z N q ≠ ∞ ∧ (O o).ψ = s.beforePsi μ ν F Z N q := by
  have hc := before_meas e hf hb
  have hy := alongside_meas (p := p) hf hw
  obtain ⟨h₁,h₂⟩ := memLp_prod_iff.mp (before_lp e hi hj)
  have he : s.sideSum F Z = Y := by
    funext z
    change sndMap p r (F z.1) + √s.q • sndMap p r (Z z.2) = _
    rw [hz]
    rfl
  have hx : ∀ z : Ω × Ξ, split e (D z + E z + V z) = C z + (R z.2).swap := by
    intro z
    change split e (fstMap p r (F z.1) + s.displacement (Z z.2) + N z.2) = _
    rw [add_assoc,split_add,hn,← add_assoc]
    rfl
  have ht := independent_pair e (μ := μ) (R := R) hf hb hw hr
  have hl := after_draw M d w j k v b hv 
    (N := fun z => (R z.2).1) (Z := fun z => (R z.2).2) hc.fst hc.snd hy ht
  have hm : Measurable (fun z : Ω × Ξ => D z + E z + V z) := by
    have hh : (fun z : Ω × Ξ => D z + E z + V z) =
        fun z => (split e).symm (C z + (R z.2).swap) :=
      funext fun z => (split e).eq_symm_apply.mpr (hx z)
    rw [hh]
    exact (split e).symm.measurable.comp
      (hc.add (measurable_swap.comp (hr.measurable.snd.comp measurable_snd)))
  have hp := identify d w j k v b M A L Y (split e) hv hfresh hc.fst hc.snd hy h₁ h₂
    D E V s.P q hσ (by
      have hh := (hm.comp (measurable_fst (β := Space r))).prodMk (side_meas hy)
      erw [Measure.map_map (reorder d w j (split e) r).measurable hh,← hl]
      congr 1
      funext z
      change ((split e (D z.1 + E z.1 + V z.1)).1,
        (split e (D z.1 + E z.1 + V z.1)).2,side Y z) = _
      rw [hx]
      rfl) o
  refine ⟨initial_start d w j k v b M A L Y hv hfresh f hB hc.fst hc.snd hy h₁ h₂ o,?_⟩
  rw [Setup.beforeKL,Setup.beforePsi,he,hd]
  exact hp

end Six.MeanDegrade
