import Six.CrossWeakProcessed

/-! # The uncorrected interfering input is the direct observation plus fresh high noise -/

noncomputable section
namespace Six.CrossWeak

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel DirectSim
  Comparison Frames FrameCov FrameBridge HeatBlocks WeakNoise TerminalRows WeakTransport
open scoped Classical RealInnerProductSpace

variable {l m : ℕ} {ι : Type} [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
    (P : Measure (Space l)) [IsProbabilityMeasure P]
    (Q N : Measure (Space m)) [IsProbabilityMeasure Q]
    {f : ι → Space l × Space m} {t : ℝ}

theorem emit_heat (hf : Measurable f)
    (hp : MeasurePreserving (fun z => z.1 + z.2) (Q.prod (normal m t)) N) :
    observation (emit μ (P.prod Q) f) Prod.fst Prod.snd t = emit μ (P.prod N) f := by
  let R := normal m t
  have ha := ((MeasurePreserving.id P).prod hp).comp (measurePreserving_prodAssoc P Q R)
  have he := ((MeasurePreserving.id μ).prod ha).comp (measurePreserving_prodAssoc μ (P.prod Q) R)
  have hm : Measurable (fun z : ι × Space l × Space m => f z.1 + z.2) :=
    (hf.comp measurable_fst).add measurable_snd
  have hs := Measure.map_prod_map (μ.prod (P.prod Q)) R hm measurable_id
  rw [Measure.map_id] at hs
  unfold R at hs
  unfold WeakTransport.observation emit heated
  rw [hs,Measure.map_map (by fun_prop) (hm.prodMap measurable_id),
    ← he.map_eq,Measure.map_map hm he.measurable]
  congr 1
  funext z
  exact Prod.ext rfl (add_assoc _ _ _)

variable {n : ℕ} (x y : Word n) (k : Constants) (v : Reference) (b : Heats)
    (d : Planes.Decomposition (low x v.g) (low y v.g))
    (j : Bool) {δ : ℝ}

local notation "w" => width k v.g
local notation "T" => parts d w (!j)
local notation "B" => weak d w j
local notation "Y" => own x y j
local notation "a" => dA k v b
local notation "c₀" => dE v b
local notation "N₀" => gaussian (DirectSim.basis (Fintype.card T)) (highHeat d w j v k a c₀ b.d)

theorem input_heat (hv : Valid v δ) (hf : Fits b v.g) :
    MeasurePreserving (fun z => z.1 + z.2) ((N₀).prod (normal (Fintype.card T) (added b)))
      (LowAxes.block T (sourceHigh d w k v b)) := by
  have hD : 0 ≤ b.d := (mul_pos (Real.exp_pos _) b.η_pos).le
  have hm (i : Fin (Fintype.card T)) : 0 ≤ highHeat d w j v k a c₀ b.d i := by
    unfold highHeat
    split
    · linarith only [hf.2, hv.hg, dE_bound v b hv,
        mul_le_mul_of_nonneg_left (x_le v hv) (sq_nonneg (c₀))]
    · exact add_nonneg hD (mul_nonneg (sq_nonneg _) k.θ_nonneg)
  have h := FineBlock.gaussian_add (DirectSim.basis (Fintype.card T))
    (highHeat d w j v k a c₀ b.d) (fun _ => added b) hm (fun _ => (added_pos b).le)
  rw [FineBlock.gaussian_const] at h
  refine ⟨h.measurable,h.map_eq.trans ?_⟩
  unfold LowAxes.block
  congr 1
  funext i
  simp only [sourceHigh,highHeat,FrameCleanRef.shared,Finset.mem_filter,Finset.mem_univ,true_and]
  split <;> rfl

theorem source_eq (hv : Valid v δ) (hf : Fits b v.g) :
    observation (target d w j Y v k b a c₀ b.d).fst Prod.fst Prod.snd (added b) =
      source x y k v b d j := by
  have he := emit_fst (Y).p.dist (noises d w j v k b a c₀ b.d)
    (measurable_of_finite (interfering x y k v b d j))
    (fun i => lowSignal d w j Y v ((Y).X i)) (measurable_of_finite _)
    (normal (Fintype.card (lowSet Y d w j v)) 1)
  have hl : (target d w j Y v k b a c₀ b.d).fst =
      emit (Y).p.dist (noises d w j v k b a c₀ b.d) (interfering x y k v b d j) := he
  rw [hl]
  exact emit_heat (Y).p.dist (LowAxes.block B (weakProfile d k v b)) N₀ _
    (measurable_of_finite (interfering x y k v b d j)) (input_heat x y k v b d j hv hf)

end Six.CrossWeak
