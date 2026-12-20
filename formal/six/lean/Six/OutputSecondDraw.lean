import Six.OutputSecondContinue
import Six.PilotSeed

/-! The independent low and high pilot noises have the joint law of
the original pilot. The letter kept with the measured table is the
actual direct signal, including when several messages share it. -/

noncomputable section
namespace Six.OutputSecond
open Letters Letters.Channel GaussianInputs FrameLabel PilotCharge Comparison
  MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory Classical

variable {n l m : ℕ} (x : Word n) (k : Constants) (d : Design x) (s : Labels x k d)
    (hw : Measurable (fun y => (s y).weight.prob)) (hp : Measurable (fun y a => ((s y).post a).prob))

def tableLaw := (law x k d ⊗ₘ PilotSeed.weightKernel s hw) ⊗ₘ PilotSeed.postKernel s hp

instance tableLaw_probability : IsProbabilityMeasure (tableLaw x k d s hw hp) := by
  unfold tableLaw
  infer_instance

abbrev Direct := Tag x d × Fin d.count

theorem table_sample :
    MeasurePreserving (fun z : Direct x d => (z.1.1,d.symbol z.2)) (tableLaw x k d s hw hp)
      ((x.p.dist.prod (stdGaussian (Space d.dimK))).map
        (fun z => (centers x k d z.1 + z.2,d.part (x.X z.1)))) := by
  obtain ⟨N,hN,he⟩ := PilotSeed.exists_draw s hw hp
  let Ω := x.I × Space d.dimK × unitInterval
  let P := x.p.dist.prod ((stdGaussian (Space d.dimK)).prod (volume : Measure unitInterval))
  let Y := fun z : Ω => centers x k d z.1 + z.2.1
  let T := fun z : Ω => ((Y z,N (z.1,Y z,z.2.2)),d.code z.1)
  have hy : Measurable Y :=
    ((measurable_of_finite (centers x k d)).comp measurable_fst).add measurable_snd.fst
  have ht : Measurable T :=
    (hy.prodMk (hN.comp (measurable_fst.prodMk (hy.prodMk measurable_snd.snd)))).prodMk
      ((measurable_of_finite d.code).comp measurable_fst)
  let f := fun z : Direct x d => (z.1.1,d.symbol z.2)
  have hf : Measurable f := measurable_fst.fst.prodMk ((measurable_of_finite d.symbol).comp measurable_snd)
  let h := fun z : x.I × Space d.dimK => (centers x k d z.1 + z.2,d.part (x.X z.1))
  have hh : Measurable h :=
    (((measurable_of_finite (centers x k d)).comp measurable_fst).add measurable_snd).prodMk
      ((measurable_of_finite (d.part ∘ x.X)).comp measurable_fst)
  have h₀ : MeasurePreserving (fun z : Ω => (z.1,z.2.1)) P (x.p.dist.prod (stdGaussian (Space d.dimK))) :=
    (MeasurePreserving.id x.p.dist).prod measurePreserving_fst
  have h₁ : P.map T = tableLaw x k d s hw hp := he
  refine ⟨hf,?_⟩
  change (tableLaw x k d s hw hp).map f = (x.p.dist.prod (stdGaussian (Space d.dimK))).map h
  rw [← h₁,← h₀.map_eq,Measure.map_map hf ht,Measure.map_map hh h₀.measurable]
  congr 1
  funext z
  exact Prod.ext rfl (d.signal z.1)

theorem split_sample (e : Space d.dimK ≃ᵐ Space l × Space m)
    (lo : x.I → Space l) (act : x.I → Space m)
    (hn : MeasurePreserving e (stdGaussian (Space d.dimK))
      ((normal l k.θ).prod (normal m k.θ)))
    (hs : ∀ i z, e (centers x k d i + z) = (lo i + (e z).1,act i + (e z).2)) :
    MeasurePreserving (fun z : Direct x d => (e z.1.1,d.symbol z.2)) (tableLaw x k d s hw hp)
      (((x.p.dist.prod (normal l k.θ)).prod (normal m k.θ)).map
        (fun z => ((lo z.1.1 + z.1.2,act z.1.1 + z.2),d.part (x.X z.1.1)))) := by
  let F := fun z : Space d.dimK × Space d.dimV => (e z.1,z.2)
  have hf : Measurable F := (e.measurable.comp measurable_fst).prodMk measurable_snd
  let ψ := fun z : x.I × Space d.dimK => (centers x k d z.1 + z.2,d.part (x.X z.1))
  have hψ : Measurable ψ :=
    (((measurable_of_finite (centers x k d)).comp measurable_fst).add measurable_snd).prodMk
      ((measurable_of_finite (d.part ∘ x.X)).comp measurable_fst)
  let φ := fun z : (x.I × Space l) × Space m =>
    ((lo z.1.1 + z.1.2,act z.1.1 + z.2),d.part (x.X z.1.1))
  have hφ : Measurable φ :=
    ((((measurable_of_finite lo).comp measurable_fst.fst).add measurable_fst.snd).prodMk
      (((measurable_of_finite act).comp measurable_fst.fst).add measurable_snd)).prodMk
      ((measurable_of_finite (d.part ∘ x.X)).comp measurable_fst.fst)
  have ht := table_sample x k d s hw hp
  have h₀ := ((measurePreserving_prodAssoc x.p.dist (normal l k.θ) (normal m k.θ)).symm
    MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id x.p.dist).prod hn)
  refine ⟨hf.comp ht.measurable,?_⟩
  have he := congrArg (Measure.map F) ht.map_eq
  rw [Measure.map_map hf ht.measurable,Measure.map_map hf hψ] at he
  refine he.trans ?_
  rw [← h₀.map_eq,Measure.map_map hφ h₀.measurable]
  congr 1
  funext z
  exact Prod.ext (hs z.1 z.2) rfl

end Six.OutputSecond
