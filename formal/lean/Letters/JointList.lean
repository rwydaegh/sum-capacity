import Letters.ListChannel

/-! One marked experiment for both receivers. The first sender uses two
independent Gaussian vectors and a family of uniform draws. The second uses
the public list and an independent uniform index. Each channel has its own
standard Gaussian noise. -/
noncomputable section

namespace Letters.JointList
open MeasureTheory ProbabilityTheory Real IndexRate Comparison Scaling
open Ensemble Receiver ListIndex MarkedRows Filter

abbrev Seed (ι E : Type*) := E × (ι → ℝ) × E
abbrev Trial (ι E : Type*) := (ι → E) × ι × Seed ι E × E × E
abbrev Marginal (ι E : Type*) := ListChannel.Trial ι (Seed ι E) E

def marginal {ι E : Type*} (f : E × E → E) (z : Trial ι E) : Marginal ι E :=
  (z.1,z.2.1,z.2.2.1,f z.2.2.2)

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def common (p v : ℝ) (u : Seed ι E) := √(p-v) • u.1
def signal (p v : ℝ) (u : Seed ι E) := common p v u + √v • u.2.2
def input₁ (p v : ℝ) (z : Trial ι E) := signal p v z.2.2.1
def input₂ (σ q : ℝ) (z : Trial ι E) := (σ * √q) • z.1 z.2.1

def output₁ (p v σ g q : ℝ) (z : Trial ι E) :=
  input₁ p v z + (σ * √g) • input₂ σ q z + z.2.2.2.1

def output₂ (p v σ τ g q : ℝ) (z : Trial ι E) :=
  (τ * √g) • input₁ p v z + input₂ σ q z + z.2.2.2.2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]
    {p v σ τ g q : ℝ}

def seeds (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] : Measure (Seed ι E) :=
  (stdGaussian E).prod ((draws ι).prod (stdGaussian E))

def law (ι E : Type*) [Fintype ι] [MeasurableSpace ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] : Measure (Trial ι E) :=
  (Measure.pi (fun _ : ι => stdGaussian E)).prod
    ((Fano.uniform ι).prod ((seeds ι E).prod ((stdGaussian E).prod (stdGaussian E))))

instance seeds_prob : IsProbabilityMeasure (seeds ι E) := by
  unfold seeds
  infer_instance

instance law_prob : IsProbabilityMeasure (law ι E) := by
  unfold law
  infer_instance

omit [BorelSpace E] [MeasurableSingletonClass ι] [Nonempty ι] in
theorem marginal_law {f : E × E → E}
    (hf : MeasurePreserving f ((stdGaussian E).prod (stdGaussian E)) (stdGaussian E)) :
    MeasurePreserving (marginal f) (law ι E) (ListChannel.law ι E (seeds ι E)) :=
  (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod hf))

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Nonempty ι] in
theorem measurable_signal (p v : ℝ) : Measurable (signal (ι := ι) (E := E) p v) :=
  (measurable_fst.const_smul _).add (measurable_snd.snd.const_smul _)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι] in
theorem signal_law (hv : 0 < v) (hp : v < p) :
    HasLaw (signal p v) (GaussianList.gaussian E p) (seeds ι E) := by
  have hx : HasLaw Prod.fst (stdGaussian E) (seeds ι E) :=
    measurePreserving_fst.hasLaw
  have hy : HasLaw (fun u : Seed ι E => u.2.2) (stdGaussian E) (seeds ι E) :=
    (measurePreserving_snd.comp measurePreserving_snd).hasLaw
  have hi : IndepFun (common p v) (fun u : Seed ι E => √v • u.2.2) (seeds ι E) :=
    indepFun_prod (measurable_id.const_smul _) (measurable_snd.const_smul _)
  have hh := Signals.combine (sub_pos.mpr hp) hv (Signals.scaled hx (sub_pos.mpr hp))
    (Signals.scaled hy hv) hi
  rw [sub_add_cancel] at hh
  exact hh

/-- Swap the first two factors in a right-associated product. -/
theorem exchange {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (a : Measure A) (b : Measure B) (c : Measure C) [SFinite a] [SFinite b] [SFinite c] :
    MeasurePreserving (fun z : A × B × C => (z.2.1,z.1,z.2.2))
      (a.prod (b.prod c)) (b.prod (a.prod c)) :=
  (measurePreserving_prodAssoc b a c).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id c)).comp
      ((measurePreserving_prodAssoc a b c).symm MeasurableEquiv.prodAssoc))

theorem pull {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun z : A × (B × C) × D => (z.2.1.1,z.1,z.2.1.2,z.2.2))
      (a.prod ((b.prod c).prod d)) (b.prod (a.prod (c.prod d))) :=
  (exchange a b (c.prod d)).comp ((MeasurePreserving.id a).prod (measurePreserving_prodAssoc b c d))

def addSlot {I F : Type*} (z : (I → F) × F) : Option I → F
  | none => z.2
  | some i => z.1 i

omit [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι] in
theorem addSlot_law :
    MeasurePreserving addSlot ((Measure.pi (fun _ : ι => stdGaussian E)).prod (stdGaussian E))
      (Measure.pi (fun _ : Option ι => stdGaussian E)) := by
  have he : addSlot (I := ι) (F := E) =
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => E)).symm := by
    funext z i
    cases i <;> rfl
  rw [he]
  exact ⟨MeasurableEquiv.measurable _, Measure.pi_map_piOptionEquivProd
    (fun _ : Option ι => stdGaussian E)⟩

def sample {I F : Type*} (V : I → F) (u : Seed I F) (n : F) : Sample I F :=
  (addSlot (addSlot (V,u.2.2),n),u.2.1)

def pack {I F : Type*} (z : Marginal I F) : I × Signals.Trial I F :=
  (z.2.1,z.2.2.1.1,sample z.1 z.2.2.1 z.2.2.2)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι] in
theorem sample_law :
    MeasurePreserving (fun z : (ι → E) × Seed ι E × E => (z.2.1.1,sample z.1 z.2.1 z.2.2))
      ((Measure.pi (fun _ : ι => stdGaussian E)).prod ((seeds ι E).prod (stdGaussian E)))
      (Signals.experiment ι E) := by
  let V := Measure.pi (fun _ : ι => stdGaussian E)
  let N := stdGaussian E
  have h : MeasurePreserving (fun z : (ι → E) × E × E => addSlot (addSlot (z.1,z.2.1),z.2.2))
      (V.prod (N.prod N)) (gaussians ι E) :=
    addSlot_law.comp ((addSlot_law.prod (MeasurePreserving.id N)).comp
      ((measurePreserving_prodAssoc V N N).symm MeasurableEquiv.prodAssoc))
  have hd : MeasurePreserving (fun z : (ι → E) × ((ι → ℝ) × E) × E =>
      (addSlot (addSlot (z.1,z.2.1.2),z.2.2),z.2.1.1))
      (V.prod (((draws ι).prod N).prod N)) (Ensemble.law ι E) :=
    Measure.measurePreserving_swap.comp (((MeasurePreserving.id (draws ι)).prod h).comp
      (pull V (draws ι) N N))
  exact ((MeasurePreserving.id N).prod hd).comp (pull V N ((draws ι).prod N) N)

omit [MeasurableSingletonClass ι] [Nonempty ι] in
theorem pack_law :
    MeasurePreserving pack (ListChannel.law ι E (seeds ι E))
      ((Fano.uniform ι).prod (Signals.experiment ι E)) :=
  ((MeasurePreserving.id (Fano.uniform ι)).prod sample_law).comp
    (exchange (Measure.pi (fun _ : ι => stdGaussian E)) (Fano.uniform ι)
      ((seeds ι E).prod (stdGaussian E)))

omit [BorelSpace E] in
/-- Drawing the index independently of the list leaves the selected entry standard Gaussian. -/
theorem selected_law :
    MeasurePreserving (fun z : Trial ι E => z.1 z.2.1) (law ι E) (stdGaussian E) := by
  let V := Measure.pi (fun _ : ι => stdGaussian E)
  let J := Fano.uniform ι
  have hm : Measurable (fun z : ι × (ι → E) => z.2 z.1) :=
    measurable_from_prod_countable_right fun i => measurable_pi_apply i
  have h : MeasurePreserving (fun z : ι × (ι → E) => (z.1,z.2 z.1)) (J.prod V)
      (J.prod (stdGaussian E)) :=
    (MeasurePreserving.id J).skew_product (g := fun (i : ι) (v : ι → E) => v i) hm
      (ae_of_all _ fun i => (measurePreserving_eval (fun _ : ι => stdGaussian E) i).map_eq)
  have he : MeasurePreserving (fun z : Trial ι E => (z.2.1,z.1)) (law ι E) (J.prod V) :=
    Measure.measurePreserving_swap.comp ((MeasurePreserving.id V).prod measurePreserving_fst)
  exact measurePreserving_snd.comp (h.comp he)

theorem input₁_law (hv : 0 < v) (hp : v < p) :
    HasLaw (input₁ p v) (GaussianList.gaussian E p) (law ι E) := by
  have hh : MeasurePreserving (fun z : Trial ι E => z.2.2.1) (law ι E) (seeds ι E) :=
    measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  exact (signal_law hv hp).fun_comp hh.hasLaw

theorem input₂_law (hq : 0 < q) (hσ : σ^2 = 1) :
    HasLaw (input₂ σ q) (GaussianList.gaussian E q) (law ι E) := by
  have hx : HasLaw (fun z : Trial ι E => z.1 z.2.1) (GaussianList.gaussian E 1) (law ι E) := by
    rw [GaussianList.gaussian_one]
    exact selected_law.hasLaw
  have hs : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have h := ListChannel.scale one_pos (show σ * √q ≠ 0 by positivity) hx
  rw [mul_pow,hσ,sq_sqrt hq.le,one_mul,mul_one] at h
  exact h

theorem powers (hv : 0 < v) (hp : v < p) (hq : 0 < q) (hσ : σ^2 = 1) :
    (∫ z, ‖input₁ p v z‖^2 ∂law ι E) = p * (Module.finrank ℝ E : ℝ) ∧
    (∫ z, ‖input₂ σ q z‖^2 ∂law ι E) = q * (Module.finrank ℝ E : ℝ) :=
  ⟨Signals.power (hv.trans hp) (input₁_law hv hp), Signals.power hq (input₂_law hq hσ)⟩

omit [Nonempty ι] in
theorem measurable_data (p v a r σ : ℝ) :
    Measurable (ListChannel.data (ι := ι) p a r σ (signal (ι := ι) (E := E) p v)) := by
  have he : Measurable (fun z : (ι → E) × ι => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hf : Measurable (fun z : Marginal ι E => z.1 z.2.1) :=
    he.comp (measurable_fst.prodMk measurable_snd.fst)
  have hx : Measurable (fun z : Marginal ι E => signal p v z.2.2.1) :=
    (measurable_signal p v).comp measurable_snd.snd.fst
  exact (measurable_fst.prodMk ((((hx.const_smul a).add
    (hf.const_smul r)).add measurable_snd.snd.snd).const_smul _)).prodMk measurable_snd.fst

def data₁ (p v σ g q : ℝ) (z : Trial ι E) : Data ι E :=
  ((z.1,(1 / √(1+p)) • output₁ p v σ g q z),z.2.1)

def data₂ (p v σ τ g q : ℝ) (z : Trial ι E) : Data ι E :=
  ((z.1,(σ / √(1+g*p)) • output₂ p v σ τ g q z),z.2.1)

omit [Nonempty ι] in
theorem first_law (hv : 0 < v) (hp : v < p) (hq : 0 < q) (hg : 0 < g) (hσ : σ^2 = 1) :
    (law ι E).map (data₁ p v σ g q) = full ι E (√(g*q/(1+p))) := by
  have he : data₁ (ι := ι) (E := E) p v σ g q =
      ListChannel.data p 1 (√g*√q) 1 (signal p v) ∘ marginal Prod.fst := by
    funext z
    have hu : (σ * √g) * (σ * √q) = √g * √q := by
      rw [mul_mul_mul_comm,← sq,hσ,one_mul]
    simp only [data₁,output₁,input₁,input₂,smul_smul,hu,Function.comp_apply,ListChannel.data,
      ListChannel.receive,marginal,one_pow,one_mul,one_smul]
  have hm := marginal_law (ι := ι) (E := E) measurePreserving_fst
  rw [he,← Measure.map_map (measurable_data _ _ _ _ _) hm.measurable,hm.map_eq]
  exact ListChannel.first_output (hv.trans hp) hq hg (signal_law hv hp) (measurable_signal p v)

omit [Nonempty ι] in
theorem second_law (hv : 0 < v) (hp : v < p) (hq : 0 < q) (hg : 0 < g)
    (hσ : σ^2 = 1) (hτ : τ^2 = 1) :
    (law ι E).map (data₂ p v σ τ g q) = full ι E (√(q/(1+g*p))) := by
  have he : data₂ (ι := ι) (E := E) p v σ τ g q =
      ListChannel.data p (τ*√g) (σ*√q) σ (signal p v) ∘ marginal Prod.snd := by
    funext z
    simp only [data₂,output₂,input₁,input₂,Function.comp_apply,ListChannel.data,
      ListChannel.receive,marginal,mul_pow,hτ,sq_sqrt hg.le,one_mul]
  have hm := marginal_law (ι := ι) (E := E) measurePreserving_snd
  rw [he,← Measure.map_map (measurable_data _ _ _ _ _) hm.measurable,hm.map_eq]
  exact ListChannel.second_output (hv.trans hp) hq hg hσ hτ (signal_law hv hp)
    (measurable_signal p v)

/-- The dummy noise has no effect on a flag. Each flag only uses the public
list and the first encoder's seed. -/
def flags (e : E) (x b : ℝ) (V : ι → E) (u : Seed ι E) : ι → ℝ :=
  Readout.flags e x b (sample V u 0)

def label (e : E) (x b p v : ℝ) (V : ι → E) (u : Seed ι E) :=
  (common p v u,flags e x b V u)

abbrev Observation (I F : Type*) := (I → F) × (F × (I → ℝ)) × F

def observe₂ (e : E) (x b p v σ τ g q : ℝ) (z : Trial ι E) : Observation ι E × ι :=
  ((z.1,label e x b p v z.1 z.2.2.1,output₂ p v σ τ g q z),z.2.1)

def retain (p σ g : ℝ) (y : Observation ι E) : (ι → E) × E :=
  (y.1,(σ / √(1+g*p)) • y.2.2)

def read (e : E) (x b p v σ g q : ℝ) (z : Trial ι E) : ι × Readout.Observation ι E :=
  (z.2.1,z.1,(label e x b p v z.1 z.2.2.1).2,
    (1 / √v) • (output₁ p v σ g q z - (label e x b p v z.1 z.2.2.1).1))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem measurable_label (e : E) (x b p v : ℝ) :
    Measurable (fun z : (ι → E) × Seed ι E => label e x b p v z.1 z.2) := by
  let i := Classical.arbitrary ι
  have hm : Measurable (fun z : (ι → E) × Seed ι E => sample z.1 z.2 0) :=
    (sample_law (ι := ι) (E := E)).measurable.snd.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hf := (Readout.measurable_observe e x b 0 0 i).snd.fst.comp hm
  exact (measurable_snd.fst.const_smul _).prodMk hf

theorem measurable_observe₂ (e : E) (x b p v σ τ g q : ℝ) :
    Measurable (observe₂ (ι := ι) e x b p v σ τ g q) := by
  have hl : Measurable (fun z : Trial ι E => label e x b p v z.1 z.2.2.1) :=
    (measurable_label e x b p v).comp (measurable_fst.prodMk measurable_snd.snd.fst)
  have hx : Measurable (input₁ (ι := ι) (E := E) p v) :=
    (measurable_signal p v).comp measurable_snd.snd.fst
  have hy : Measurable (input₂ (ι := ι) (E := E) σ q) :=
    selected_law.measurable.const_smul _
  have ho : Measurable (output₂ (ι := ι) (E := E) p v σ τ g q) :=
    ((hx.const_smul _).add hy).add measurable_snd.snd.snd.snd
  exact (measurable_fst.prodMk (hl.prodMk ho)).prodMk measurable_snd.fst

/-- At every fixed list the common label and first signal come from a seed
independent of the pair consisting of the uniform label and the second signal. -/
theorem independent (e : E) (x b p v σ q : ℝ) (V : ι → E) :
    IndepFun (fun z : ι × Seed ι E => (label e x b p v V z.2,signal p v z.2))
      (fun z => (z.1,(σ * √q) • V z.1)) ((Fano.uniform ι).prod (seeds ι E)) := by
  have hl : Measurable (label e x b p v V) :=
    (measurable_label e x b p v).comp (measurable_const.prodMk measurable_id)
  exact (indepFun_prod (measurable_of_countable (fun j => (j,(σ * √q) • V j)))
    (hl.prodMk (measurable_signal p v))).symm

/-- The physical first output after removing the common Gaussian and
rescaling has the exact marked decoder law, including the transmitted index. -/
theorem read_law {s : ℝ} (hv : 0 < v) (hσ : σ^2 = 1) (hg : 0 < g) (hq : 0 < q)
    (hs : 0 < s) (he : v = g*q / s^2) (e : E) (x b p : ℝ) :
    (law ι E).map (read e x b p v σ g q) = Readout.joint ι e x b s (1 / √v) := by
  have hm := (pack_law (ι := ι) (E := E)).comp (marginal_law measurePreserving_fst)
  let f := fun z : ι × Signals.Trial ι E => (z.1,Signals.read e x b p v σ g q z.1 z.2)
  have hf : Measurable f := by
    have hu : f = fun z : ι × Signals.Trial ι E =>
        (z.1,Readout.observe e x b s (1 / √v) z.1 z.2.2) := by
      funext z
      simp only [f,Signals.read,Signals.cancellation hv hσ hg hq hs he]
      rfl
    rw [hu]
    exact measurable_fst.prodMk ((Readout.observation_map e x b s (1 / √v)).comp
      (measurable_fst.prodMk measurable_snd.snd))
  have hu : read (ι := ι) e x b p v σ g q = f ∘ (pack ∘ marginal Prod.fst) := rfl
  rw [hu,← Measure.map_map hf hm.measurable,hm.map_eq]
  exact Signals.read_law hv hσ hg hq hs he e x b p

def augmented (ι : Type*) [MeasurableSpace ι] [Fintype ι] (e : E) (x b p v σ τ g q : ℝ) :=
  (law ι E).map (observe₂ e x b p v σ τ g q)

instance augmented_prob (e : E) (x b p v σ τ g q : ℝ) :
    IsProbabilityMeasure (augmented ι e x b p v σ τ g q) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_observe₂ e x b p v σ τ g q).aemeasurable).2 inferInstance

omit [FiniteDimensional ℝ E] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Nonempty ι] in
theorem measurable_retain (p σ g : ℝ) : Measurable (retain (ι := ι) (E := E) p σ g) :=
  measurable_fst.prodMk (measurable_snd.snd.const_smul _)

theorem projection (hv : 0 < v) (hp : v < p) (hq : 0 < q) (hg : 0 < g)
    (hσ : σ^2 = 1) (hτ : τ^2 = 1) (e : E) (x b : ℝ) :
    (augmented ι e x b p v σ τ g q).map (Prod.map (retain p σ g) id) =
      full ι E (√(q/(1+g*p))) := by
  have hm : Measurable (Prod.map (retain (ι := ι) (E := E) p σ g) (id : ι → ι)) :=
    ((measurable_retain p σ g).comp measurable_fst).prodMk measurable_snd
  rw [augmented,Measure.map_map hm (measurable_observe₂ _ _ _ _ _ _ _ _ _)]
  exact second_law hv hp hq hg hσ hτ

omit [MeasurableSingletonClass ι] in
/-- The uniform index is independent of the public list and the entire
first common word before either output is observed. -/
theorem side_law (e : E) (x b p v : ℝ) :
    (law ι E).map (fun z => ((z.1,label e x b p v z.1 z.2.2.1),z.2.1)) =
      (((Measure.pi (fun _ : ι => stdGaussian E)).prod (seeds ι E)).map
        (fun z => (z.1,label e x b p v z.1 z.2))).prod (Fano.uniform ι) := by
  let V := Measure.pi (fun _ : ι => stdGaussian E)
  let J := Fano.uniform ι
  let S := seeds ι E
  have ha : MeasurePreserving (fun z : Trial ι E => (z.1,z.2.1,z.2.2.1))
      (law ι E) (V.prod (J.prod S)) :=
    (MeasurePreserving.id V).prod ((MeasurePreserving.id J).prod measurePreserving_fst)
  have hb : MeasurePreserving (fun z : Trial ι E => ((z.1,z.2.2.1),z.2.1))
      (law ι E) ((V.prod S).prod J) :=
    Measure.measurePreserving_swap.comp ((exchange V J S).comp ha)
  have hl := measurable_fst.prodMk (measurable_label (ι := ι) e x b p v)
  have h := (show MeasurePreserving (fun z => (z.1,label e x b p v z.1 z.2))
      (V.prod S) ((V.prod S).map (fun z => (z.1,label e x b p v z.1 z.2))) from
      ⟨hl,rfl⟩).prod (MeasurePreserving.id J)
  exact (h.comp hb).map_eq

open InformationTheory

def disclosure {I F : Type*} [MeasurableSpace F] [MeasurableSpace I] (ν : Measure (Data I F)) :=
  klDiv ν.fst (ν.fst.fst.prod ν.fst.snd)

variable {k n : ℕ}

def markedData₁ (g σ : ℝ) (k n : ℕ) :=
  (law (Index k n) (Space n)).map (data₁ (P k n) (w g k n) σ g (Q k n))

def markedData₂ (g σ τ : ℝ) (k n : ℕ) :=
  (law (Index k n) (Space n)).map (data₂ (P k n) (w g k n) σ τ g (Q k n))

def markedRead (g σ : ℝ) (k n : ℕ) :=
  (law (Index k n) (Space n)).map (read (axis n) (x k n)
    (Detection.threshold (Separation.β k) (x k n)) (P k n) (w g k n) σ g (Q k n))

def markedObservation (g σ τ : ℝ) (k n : ℕ) :=
  augmented (Index k n) (axis n) (x k n) (Detection.threshold (Separation.β k) (x k n))
    (P k n) (w g k n) σ τ g (Q k n)

theorem disclosure_eq (hn : 0 < n) (l : ℝ) :
    2 * (disclosure (full (Index k n) (Space n) l)).toReal / n = ListLoss.cost k n l := by
  let j : Index k n := ⟨0,pow_pos hn (k-1)⟩
  let : IsProbabilityMeasure (GaussianList.gaussian (Space n) 1) :=
    GaussianList.gaussian_probability one_pos
  let : IsProbabilityMeasure (GaussianList.gaussian (Space n) (1+l^2)) :=
    GaussianList.gaussian_probability (by positivity)
  rw [disclosure,ListIndex.marginal l j,ListLoss.cost,dite_eq_left hn]
  rfl

/-- Both disclosure terms and both index rates refer to the same experiment.
The last inequality retains the common label at receiver two. -/
structure Verified (g σ τ : ℝ) (k n : ℕ) : Prop where
  power₁ : (∫ z, ‖input₁ (P k n) (w g k n) z‖^2 ∂law (Index k n) (Space n)) = P k n * n
  power₂ : (∫ z, ‖input₂ σ (Q k n) z‖^2 ∂law (Index k n) (Space n)) = Q k n * n
  cost₁ : 2 * (disclosure (markedData₁ g σ k n)).toReal / n = MarkedPhase.e₁ g k n
  cost₂ : 2 * (disclosure (markedData₂ g σ τ k n)).toReal / n = MarkedPhase.e₂ g k n
  index₁ : 2 * (klDiv (markedRead g σ k n) (Fano.reference (markedRead g σ k n))).toReal / n =
    IndexRate.rate g k n
  index₂ : (row g k n).b₂ =
    2 * (info (markedData₂ g σ τ k n) (Fano.uniform (Index k n))).toReal / n
  withLabel : (row g k n).b₂ ≤ 2 * (info (markedObservation g σ τ k n)
    (Fano.uniform (Index k n))).toReal / n

theorem marked_information (hn : 0 < n) (hg : 0 < g) (hs : 0 < s k n)
    (hv : 0 < w g k n) (hp : w g k n < P k n) (hσ : σ^2 = 1) (hτ : τ^2 = 1) :
    Verified g σ τ k n := by
  let : Nonempty (Index k n) := ⟨⟨0,pow_pos hn (k-1)⟩⟩
  have hq : 0 < Q k n := by unfold Q; positivity
  have h₁ : markedData₁ g σ k n = full (Index k n) (Space n) (ListLoss.first g k n) :=
    first_law hv hp hq hg hσ
  have h₂ : markedData₂ g σ τ k n = full (Index k n) (Space n) (ListLoss.second g k n) :=
    second_law hv hp hq hg hσ hτ
  obtain ⟨hp₁,hp₂⟩ := powers (ι := Index k n) (E := Space n) hv hp hq hσ
  simp only [Space,finrank_euclideanSpace_fin] at hp₁ hp₂
  refine ⟨hp₁,hp₂,?_,?_,?_,?_,?_⟩
  · rw [h₁]
    exact disclosure_eq hn _
  · rw [h₂]
    exact disclosure_eq hn _
  · rw [markedRead,read_law hv hσ hg hq hs rfl]
    rfl
  · rw [h₂]
    exact second_row hg k n hn
  · unfold markedObservation
    exact ListChannel.conservative hg hn _ (measurable_retain _ _ _)
      (projection hv hp hq hg hσ hτ _ _ _)

theorem eventually_verified (hk : 3 ≤ k) (hg : 0 < g) (hσ : σ^2 = 1) (hτ : τ^2 = 1) :
    ∀ᶠ n in atTop, Verified g σ τ k n := by
  filter_upwards [large hk,private_noise hk hg,eventually_gt_atTop 0] with n hl hw hn
  exact marked_information hn hg (Detection.signal hl).1 hw.1 hw.2.1 hσ hτ

end Letters.JointList
