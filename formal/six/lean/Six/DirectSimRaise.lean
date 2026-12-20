import Six.CrossWeakImage
import Six.DirectSimMoment

/-! Adding independent high heat to the input side of the comparison
leaves the weak component fixed and increases both high variances by
the same amount. -/

noncomputable section
namespace Six.DirectSim

open MeasureTheory ProbabilityTheory Letters.Channel GaussianInputs FrameLabel
  Comparison Frames TerminalRows HeatBlocks WeakTransport
open scoped Classical

section Reading

variable {l m : ℕ} {ι Ω : Type} [MeasurableSpace ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (π : Measure ι) [IsProbabilityMeasure π]
    (L : Measure (Space l)) [IsProbabilityMeasure L]
    (H K : Measure (Space m)) [IsProbabilityMeasure H]
    {Z : Ω → Space l} {W : Ω → Space m} {f : ι → Space l × Space m} {s : ℝ}

theorem read_after (hf : Measurable f) (hz : Measurable Z) (hw : Measurable W)
    (hp : μ.map (fun ω => (Z ω,W ω)) = CrossWeak.emit π (L.prod H) f)
    (hh : MeasurePreserving (fun z => z.1 + z.2) (H.prod (normal m s)) K) :
    WeakTransport.observation μ Z W s = CrossWeak.emit π (L.prod K) f := by
  let N := normal m s
  have he := ((MeasurePreserving.id π).prod (((MeasurePreserving.id L).prod hh).comp
    (measurePreserving_prodAssoc L H N))).comp (measurePreserving_prodAssoc π (L.prod H) N)
  have hk : Measurable (fun z : ι × Space l × Space m => f z.1 + z.2) :=
    (hf.comp measurable_fst).add measurable_snd
  have hg : Measurable (fun z : (Space l × Space m) × Space m => (z.1.1,z.1.2 + z.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
  have hm := Measure.map_prod_map μ N (hz.prodMk hw) measurable_id
  rw [Measure.map_id,hp,CrossWeak.emit] at hm
  have ha := Measure.map_prod_map (π.prod (L.prod H)) N hk measurable_id
  rw [Measure.map_id] at ha
  have h' := congrArg (Measure.map (fun z : (Space l × Space m) × Space m =>
    (z.1.1,z.1.2 + z.2))) hm
  rw [ha,Measure.map_map hg (hk.prodMap measurable_id),
    Measure.map_map hg ((hz.prodMk hw).prodMap measurable_id)] at h'
  refine h'.symm.trans ?_
  rw [CrossWeak.emit,← he.map_eq,Measure.map_map hk he.measurable]
  congr 1
  funext z
  exact Prod.ext rfl (add_assoc _ _ _)

end Reading

variable {n : ℕ} {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q)
    (w : ℝ) (j : Bool) (x : Word n) (v : Reference) (k : Constants) (b : Heats)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Space (Fintype.card (weak d w j))}
    {W : Ω → Space (Fintype.card (parts d w (!j)))}
    {a c t s : ℝ}

local notation "l" => Fintype.card (weak d w j)
local notation "m" => Fintype.card (parts d w (!j))
local notation "p" => Fintype.card (lowSet x d w j v)

theorem target_fst (a c t : ℝ) :
    (target d w j x v k b a c t).fst =
      CrossWeak.emit x.p.dist (noises d w j v k b a c t)
        (fun i => (weakSignal d w j (x.X i), highSignal d w j a c (x.X i))) :=
  CrossWeak.emit_fst x.p.dist (noises d w j v k b a c t)
    (measurable_of_finite (fun i => (weakSignal d w j (x.X i), highSignal d w j a c (x.X i))))
    (fun i => lowSignal d w j x v (x.X i)) (measurable_of_finite _) (normal p 1)

theorem target_heat (ht : 0 ≤ t) (hs : 0 ≤ s) (hc : c^2*(v.g*v.r) ≤ t)
    (hz : Measurable Z) (hw : Measurable W)
    (hp : μ.map (fun ω => (Z ω,W ω)) = (target d w j x v k b a c t).fst) :
    WeakTransport.observation μ Z W s = (target d w j x v k b a c (t+s)).fst := by
  have hh (i : Fin m) : 0 ≤ highHeat d w j v k a c t i :=
    ite_nonneg (sub_nonneg.mpr hc) (add_nonneg ht (mul_nonneg (sq_nonneg _) k.θ_nonneg))
  have he := FineBlock.gaussian_add (basis m) _ (fun _ => s) hh (fun _ => hs)
  have hg : (fun i => highHeat d w j v k a c t i + s) = highHeat d w j v k a c (t+s) := by
    funext i
    unfold highHeat
    split <;> ring
  rw [FineBlock.gaussian_const,hg] at he
  rw [target_fst] at hp ⊢
  exact read_after x.p.dist (gaussian (basis l) (weakHeat d w j v k b)) _ _
    (measurable_of_finite _) hz hw hp he

end Six.DirectSim
