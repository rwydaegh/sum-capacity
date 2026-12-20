import Letters.JointList
import Letters.ChannelResidual
import Letters.GaussianChannel

/-! The two channel inputs at a fixed public list in the marked phase. -/
noncomputable section

namespace Letters.JointList
open MeasureTheory ProbabilityTheory Real IndexRate Comparison Scaling Filter

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Nonempty ι] {n k : ℕ} {p v σ τ g q : ℝ}

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι] in
theorem signal_energy (p v : ℝ) :
    Integrable (fun u => ‖signal p v u‖ ^ 2) (seeds ι (Space n)) := by
  have hi : MemLp (id : Space n → Space n) 2 (stdGaussian (Space n)) :=
    IsGaussian.memLp_two_id
  have hg : MemLp (fun u : Seed ι (Space n) => u.1) 2 (seeds ι (Space n)) :=
    hi.comp_measurePreserving measurePreserving_fst
  have hz : MemLp (fun u : Seed ι (Space n) => u.2.2) 2 (seeds ι (Space n)) :=
    hi.comp_measurePreserving (measurePreserving_snd.comp measurePreserving_snd)
  exact (memLp_two_iff_integrable_sq_norm (measurable_signal p v).aestronglyMeasurable).mp
    ((hg.const_smul (√(p-v))).add (hz.const_smul (√v)))

/-- The label contains the common Gaussian vector and the flags. -/
def sender₁ (e : Space n) (x b p v : ℝ) (V : ι → Space n) : Channel.Input n where
  Ω := Seed ι (Space n)
  μ := seeds ι (Space n)
  W := Space n × (ι → ℝ)
  label := label e x b p v V
  X := signal p v
  measurable_label := (measurable_label e x b p v).comp (measurable_const.prodMk measurable_id)
  measurable_X := measurable_signal p v
  energy := signal_energy p v

/-- Revealing the index determines the second vector even for a list
containing repeated entries. -/
def sender₂ (σ q : ℝ) (V : ι → Space n) : Channel.Input n where
  Ω := ι
  μ := Fano.uniform ι
  W := ι
  label := id
  X := fun j => (σ * √q) • V j
  measurable_label := measurable_id
  measurable_X := measurable_of_countable _
  energy := Integrable.of_finite

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem sender₁_power (hn : 0 < n) (hv : 0 < v) (hp : v < p)
    (e : Space n) (x b : ℝ) (V : ι → Space n) :
    (sender₁ e x b p v V).power = p := by
  change (∫ u, ‖signal p v u‖^2 ∂seeds ι (Space n)) / n = p
  rw [Signals.power (hv.trans hp) (signal_law hv hp)]
  simp only [Space,finrank_euclideanSpace_fin]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem sender₂_energy (hn : 0 < n) (hq : 0 < q) (hσ : σ^2 = 1) :
    let V := Measure.pi (fun _ : ι => stdGaussian (Space n))
    let f := fun z : (ι → Space n) × ι => ‖(σ * √q) • z.1 z.2‖ ^ 2
    Integrable f (V.prod (Fano.uniform ι)) ∧ (∫ z, f z ∂V.prod (Fano.uniform ι)) = q * n := by
  intro V f
  have hm : MeasurePreserving (fun z : Trial ι (Space n) => (z.1,z.2.1))
      (law ι (Space n)) (V.prod (Fano.uniform ι)) :=
    (MeasurePreserving.id V).prod measurePreserving_fst
  have he : Measurable (fun z : (ι → Space n) × ι => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hf : Measurable f := (he.const_smul (σ * √q)).norm.pow_const _
  have hh : (∫ z, f z ∂V.prod (Fano.uniform ι)) = q * n := by
    refine (hm.hasLaw.integral_comp hf.aestronglyMeasurable).symm.trans ?_
    have h := Signals.power hq (input₂_law (ι := ι) (E := Space n) hq hσ)
    simp only [Space,finrank_euclideanSpace_fin] at h
    exact h
  exact ⟨Integrable.of_integral_ne_zero (hh.trans_ne (by positivity)),hh⟩

theorem sender₂_power (hn : 0 < n) (hq : 0 < q) (hσ : σ^2 = 1) :
    let V := Measure.pi (fun _ : ι => stdGaussian (Space n))
    Integrable (fun u => (sender₂ σ q u).power) V ∧
      (∫ u, (sender₂ σ q u).power ∂V) = q := by
  intro V
  obtain ⟨hi,he⟩ := sender₂_energy (ι := ι) hn hq hσ
  refine ⟨hi.integral_prod_left.div_const _,?_⟩
  change (∫ u, (∫ j, ‖(σ * √q) • u j‖^2 ∂Fano.uniform ι) / (n:ℝ) ∂V) = q
  rw [integral_div,← integral_prod _ hi,he]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem private_zero (a σ q : ℝ) (V : ι → Space n) (x : Channel.Input n) :
    Channel.row a (sender₂ σ q V) x true true = 0 := by
  have h := Channel.after_decoding a (sender₂ σ q V) x (A := id)
    measurable_id (sender₂ σ q V).measurable_X rfl
  change Channel.output a (sender₂ σ q V) x true true =
    Channel.residual a (sender₂ σ q V) x at h
  rw [Channel.row,h,sub_self,mul_zero]

abbrev Draw₁ (I E : Type) := (I → E) × (Seed I E × I) × E
abbrev Draw₂ (I E : Type) := (I → E) × (I × Seed I E) × E

def drawLaw₁ (ι : Type) [Fintype ι] [MeasurableSpace ι] (n : ℕ) : Measure (Draw₁ ι (Space n)) :=
  (Measure.pi (fun _ : ι => stdGaussian (Space n))).prod
    (((seeds ι (Space n)).prod (Fano.uniform ι)).prod (stdGaussian (Space n)))

def drawLaw₂ (ι : Type) [Fintype ι] [MeasurableSpace ι] (n : ℕ) : Measure (Draw₂ ι (Space n)) :=
  (Measure.pi (fun _ : ι => stdGaussian (Space n))).prod
    (((Fano.uniform ι).prod (seeds ι (Space n))).prod (stdGaussian (Space n)))

def channel₁ (e : Space n) (x b p v σ g q : ℝ) (z : Draw₁ ι (Space n)) :
    Observation ι (Space n) × ι :=
  let X := sender₁ e x b p v z.1
  let Y := sender₂ σ q z.1
  ((z.1,X.label z.2.1.1,Channel.observation (σ * √g) X Y z.2),Y.label z.2.1.2)

def channel₂ (e : Space n) (x b p v σ τ g q : ℝ) (z : Draw₂ ι (Space n)) :
    Observation ι (Space n) × ι :=
  let X := sender₁ e x b p v z.1
  let Y := sender₂ σ q z.1
  ((z.1,X.label z.2.1.2,Channel.observation (τ * √g) Y X z.2),Y.label z.2.1.1)

def observe₁ (e : Space n) (x b p v σ g q : ℝ) (z : Trial ι (Space n)) :
    Observation ι (Space n) × ι :=
  ((z.1,label e x b p v z.1 z.2.2.1,output₁ p v σ g q z),z.2.1)

theorem measurable_channel₁ (e : Space n) (x b p v σ g q : ℝ) :
    Measurable (channel₁ (ι := ι) e x b p v σ g q) := by
  have he : Measurable (fun z : (ι → Space n) × ι => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hf : Measurable (fun z : Draw₁ ι (Space n) => z.1 z.2.1.2) :=
    he.comp (measurable_fst.prodMk measurable_snd.fst.snd)
  have hl : Measurable (fun z : Draw₁ ι (Space n) => label e x b p v z.1 z.2.1.1) :=
    (measurable_label e x b p v).comp (measurable_fst.prodMk measurable_snd.fst.fst)
  have hx : Measurable (fun z : Draw₁ ι (Space n) => signal p v z.2.1.1) :=
    (measurable_signal p v).comp measurable_snd.fst.fst
  exact (measurable_fst.prodMk (hl.prodMk ((hx.add
    ((hf.const_smul (σ * √q)).const_smul (σ * √g))).add measurable_snd.snd))).prodMk
      measurable_snd.fst.snd

theorem measurable_channel₂ (e : Space n) (x b p v σ τ g q : ℝ) :
    Measurable (channel₂ (ι := ι) e x b p v σ τ g q) := by
  have he : Measurable (fun z : (ι → Space n) × ι => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hf : Measurable (fun z : Draw₂ ι (Space n) => z.1 z.2.1.1) :=
    he.comp (measurable_fst.prodMk measurable_snd.fst.fst)
  have hl : Measurable (fun z : Draw₂ ι (Space n) => label e x b p v z.1 z.2.1.2) :=
    (measurable_label e x b p v).comp (measurable_fst.prodMk measurable_snd.fst.snd)
  have hx : Measurable (fun z : Draw₂ ι (Space n) => signal p v z.2.1.2) :=
    (measurable_signal p v).comp measurable_snd.fst.snd
  exact (measurable_fst.prodMk (hl.prodMk (((hf.const_smul (σ * √q)).add
    (hx.const_smul (τ * √g))).add measurable_snd.snd))).prodMk measurable_snd.fst.fst

/-- Sampling the first channel at each list recovers the first marginal
of the experiment, retaining both common labels and the raw observation. -/
theorem channel₁_law (e : Space n) (x b p v σ g q : ℝ) :
    (drawLaw₁ ι n).map (channel₁ e x b p v σ g q) =
      (law ι (Space n)).map (observe₁ e x b p v σ g q) := by
  let V := Measure.pi (fun _ : ι => stdGaussian (Space n))
  let J := Fano.uniform ι
  let S := seeds ι (Space n)
  let N := stdGaussian (Space n)
  have h : MeasurePreserving (fun z : Trial ι (Space n) => (z.1,(z.2.2.1,z.2.1),z.2.2.2.1))
      (law ι (Space n)) (drawLaw₁ ι n) :=
    ((MeasurePreserving.id V).prod ((Measure.measurePreserving_swap.prod
      (MeasurePreserving.id N)).comp ((measurePreserving_prodAssoc J S N).symm
        MeasurableEquiv.prodAssoc))).comp (marginal_law measurePreserving_fst)
  rw [← h.map_eq,Measure.map_map (measurable_channel₁ _ _ _ _ _ _ _ _) h.measurable]
  rfl

/-- Receiver two uses the opposite order of the two input spaces. -/
theorem channel₂_law (e : Space n) (x b p v σ τ g q : ℝ) :
    (drawLaw₂ ι n).map (channel₂ e x b p v σ τ g q) =
      augmented ι e x b p v σ τ g q := by
  let V := Measure.pi (fun _ : ι => stdGaussian (Space n))
  let J := Fano.uniform ι
  let S := seeds ι (Space n)
  let N := stdGaussian (Space n)
  have h : MeasurePreserving (fun z : Trial ι (Space n) => (z.1,(z.2.1,z.2.2.1),z.2.2.2.2))
      (law ι (Space n)) (drawLaw₂ ι n) :=
    ((MeasurePreserving.id V).prod ((measurePreserving_prodAssoc J S N).symm
      MeasurableEquiv.prodAssoc)).comp (marginal_law measurePreserving_snd)
  rw [← h.map_eq,Measure.map_map (measurable_channel₂ _ _ _ _ _ _ _ _ _) h.measurable]
  unfold augmented
  congr 1
  funext z
  change ((z.1,label e x b p v z.1 z.2.2.1,
    input₂ σ q z + (τ * √g) • input₁ p v z + z.2.2.2.2),z.2.1) = _
  rw [add_comm (input₂ σ q z)]
  rfl

def clean (v : ℝ) (z : Observation ι (Space n) × ι) : ι × Readout.Observation ι (Space n) :=
  (z.2,z.1.1,z.1.2.1.2,(1 / √v) • (z.1.2.2 - z.1.2.1.1))

omit [Fintype ι] [MeasurableSingletonClass ι] [Nonempty ι] in
theorem measurable_clean (v : ℝ) : Measurable (clean (ι := ι) (n := n) v) :=
  measurable_snd.prodMk (measurable_fst.fst.prodMk (measurable_fst.snd.fst.snd.prodMk
    ((measurable_fst.snd.snd.sub measurable_fst.snd.fst.fst).const_smul (1 / √v))))

theorem channel_read {s : ℝ} (hv : 0 < v) (hσ : σ^2 = 1) (hg : 0 < g) (hq : 0 < q)
    (hs : 0 < s) (he : v = g*q / s^2) (e : Space n) (x b p : ℝ) :
    (drawLaw₁ ι n).map (clean v ∘ channel₁ e x b p v σ g q) =
      Readout.joint ι e x b s (1 / √v) := by
  have hm : Measurable (observe₁ (ι := ι) e x b p v σ g q) :=
    (measurable_channel₁ e x b p v σ g q).comp
      (measurable_fst.prodMk ((measurable_snd.snd.fst.prodMk measurable_snd.fst).prodMk
        measurable_snd.snd.snd.fst))
  rw [← Measure.map_map (measurable_clean v) (measurable_channel₁ _ _ _ _ _ _ _ _),
    channel₁_law,Measure.map_map (measurable_clean v) hm]
  exact read_law hv hσ hg hq hs he e x b p

theorem channel_bound (hn : 0 < n) (hg : 0 < g) (hv : 0 < v) (hp : v < P k n)
    (hσ : σ^2 = 1) (hτ : τ^2 = 1) (e : Space n) (x b : ℝ)
    [Nonempty (Index k n)] :
    (MarkedRows.row g k n).b₂ ≤ 2 * (ListIndex.info ((drawLaw₂ (Index k n) n).map
      (channel₂ e x b (P k n) v σ τ g (Q k n))) (Fano.uniform (Index k n))).toReal / n := by
  rw [channel₂_law]
  exact ListChannel.conservative hg hn _ (measurable_retain _ _ _)
    (projection hv hp (by unfold Q; positivity) hg hσ hτ _ _ _)

/-- With the index known, the first receiver's residual is pure noise. -/
theorem first_residual (x : Channel.Input n) (a σ q : ℝ) (V : ι → Space n) :
    Channel.residual a x (sender₂ σ q V) =
      Smoothed.entropy (stdGaussian (Space n)) (fun _ => (0 : Space n)) := by
  let μ := x.μ.prod (Fano.uniform ι)
  let Z := fun _z : x.Ω × ι => (0 : Space n)
  let f := fun j => a • ((σ * √q) • V j)
  have hzi : IndepFun Z Prod.snd μ :=
    indepFun_prod (measurable_const (a := (0 : Space n))) measurable_id
  have hzg : μ.map Z = (stdGaussian (Space n)).map (fun z => √(0:ℝ) • z) := by
    simp [Z]
  have hf : Measurable f := measurable_of_countable _
  have hh := GaussianChannel.entropyGiven_gaussian_add measurable_snd measurable_const
    hzi (le_refl 0) hzg hf
  change Smoothed.entropyGiven μ Prod.snd (fun z => f z.2) = _
  simpa [Z] using hh

/-- The second label fixes the interference at the first receiver. Given
that label, the conditional entropy increment is purely Gaussian. -/
theorem first_own (hn : 0 < n) (hv : 0 < v) (hp : v < p) (e : Space n)
    (x b a σ q : ℝ) (V : ι → Space n) :
    Channel.row a (sender₁ e x b p v V) (sender₂ σ q V) false true = log (1+p) := by
  let μ := (seeds ι (Space n)).prod (Fano.uniform ι)
  let X := fun z : Seed ι (Space n) × ι => signal p v z.1
  let f := fun j => a • ((σ * √q) • V j)
  let c := Smoothed.entropy (stdGaussian (Space n)) (fun _ => (0 : Space n))
  have hm : Measurable X := (measurable_signal p v).comp measurable_fst
  have hi : IndepFun X Prod.snd μ := indepFun_prod (measurable_signal p v) measurable_id
  have hg : HasLaw X (GaussianList.gaussian (Space n) p) μ :=
    (signal_law hv hp).fun_comp measurePreserving_fst.hasLaw
  have hf : Measurable f := measurable_of_countable _
  have hx : Smoothed.entropyGiven μ Prod.snd (fun z => X z + f z.2) =
      c + (n:ℝ) / 2 * log (1 + p) := by
    have hh := GaussianChannel.entropyGiven_gaussian_add measurable_snd hm hi
      (hv.trans hp).le (hg.map_eq.trans (GaussianList.gaussian_eq_map _ (hv.trans hp))) hf
    simpa only [Space,finrank_euclideanSpace_fin] using hh
  have hz : Smoothed.entropyGiven μ Prod.snd (fun z => f z.2) = c :=
    first_residual (sender₁ e x b p v V) a σ q V
  change 2 / (n:ℝ) * (Smoothed.entropyGiven μ Prod.snd (fun z => X z + f z.2) -
    Smoothed.entropyGiven μ Prod.snd (fun z => f z.2)) = _
  rw [hx,hz,add_sub_cancel_left]
  field_simp

/-- At receiver two, conditioning on the index gives a translated
Gaussian of variance 1 + a² p. -/
theorem second_known (hv : 0 < v) (hp : v < p) {a : ℝ} (ha : a ≠ 0)
    (e : Space n) (x b σ q : ℝ) (V : ι → Space n) :
    Channel.output a (sender₂ σ q V) (sender₁ e x b p v V) true false =
      Smoothed.entropy (stdGaussian (Space n)) (fun _ => (0 : Space n)) +
        (n:ℝ) / 2 * log (1+a^2*p) := by
  let μ := (Fano.uniform ι).prod (seeds ι (Space n))
  let X := fun z : ι × Seed ι (Space n) => a • signal p v z.2
  let f := fun j => (σ * √q) • V j
  have hm : Measurable X := ((measurable_signal p v).comp measurable_snd).const_smul a
  have hi : IndepFun X Prod.fst μ :=
    (indepFun_prod measurable_id ((measurable_signal p v).const_smul a)).symm
  have hg : HasLaw X (GaussianList.gaussian (Space n) (a^2*p)) μ :=
    (ListChannel.scale (hv.trans hp) ha (signal_law hv hp)).fun_comp measurePreserving_snd.hasLaw
  have hu : 0 < a^2*p := mul_pos (sq_pos_of_ne_zero ha) (hv.trans hp)
  have hf : Measurable f := measurable_of_countable _
  have hh := GaussianChannel.entropyGiven_gaussian_add measurable_fst hm hi
    hu.le (hg.map_eq.trans (GaussianList.gaussian_eq_map _ hu)) hf
  change Smoothed.entropyGiven μ Prod.fst (fun z => f z.1 + X z) = _
  simp_rw [add_comm (f _)]
  simpa only [Space,finrank_euclideanSpace_fin] using hh

open Smoothed
open scoped ProbabilityTheory

/-- An independent second label has no effect on the conditional law
of the desired input given its own label. -/
theorem conditional_first (x y : Channel.Input n) :
    condDistrib (fun z => x.X z.1) (Prod.map x.label y.label) (x.μ.prod y.μ)
      =ᵐ[(x.μ.prod y.μ).map (Prod.map x.label y.label)]
        (condDistrib x.X x.label x.μ).prodMkRight y.W := by
  have ha := x.measurable_label
  have hb := y.measurable_label
  have hx := x.measurable_X
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (ha.prodMap hb)
    (hx.comp measurable_fst) ?_
  rw [← Measure.map_prod_map _ _ ha hb]
  let : IsProbabilityMeasure (x.μ.map x.label) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (y.μ.map y.label) :=
    (Measure.isProbabilityMeasure_map_iff hb.aemeasurable).mpr inferInstance
  refine Measure.ext_prod₃' fun {s t u} hs ht hu => ?_
  have he : (fun z : x.Ω × y.Ω => (Prod.map x.label y.label z,(x.X ∘ Prod.fst) z)) ⁻¹'
      ((s ×ˢ t) ×ˢ u) = ((fun z => (x.label z,x.X z)) ⁻¹' (s ×ˢ u)) ×ˢ (y.label ⁻¹' t) := by
    ext z
    simp [and_right_comm]
  rw [Measure.map_apply ((ha.prodMap hb).prodMk (hx.comp measurable_fst)) ((hs.prod ht).prod hu),
    he,Measure.prod_prod,← Measure.map_apply (ha.prodMk hx) (hs.prod hu),
    ← Measure.map_apply hb ht,← compProd_map_condDistrib ha.aemeasurable hx.aemeasurable,
    Measure.compProd_apply_prod hs hu, Measure.compProd_apply_prod (hs.prod ht) hu,
    setLIntegral_prod _ (Kernel.measurable_coe _ hu).aemeasurable]
  simp only [Kernel.prodMkRight_apply,setLIntegral_const]
  exact (lintegral_mul_const _ (Kernel.measurable_coe _ hu)).symm

theorem entropyGiven_first (x y : Channel.Input n) :
    entropyGiven (x.μ.prod y.μ) (Prod.map x.label y.label) (fun z => x.X z.1) =
      entropyGiven x.μ x.label x.X := by
  have : IsProbabilityMeasure (y.μ.map y.label) :=
    (Measure.isProbabilityMeasure_map_iff y.measurable_label.aemeasurable).mpr inferInstance
  unfold entropyGiven conditional
  calc
    _ = ∫ w, entropy (condDistrib x.X x.label x.μ w.1) id
        ∂(x.μ.prod y.μ).map (Prod.map x.label y.label) := by
      apply integral_congr_ae
      filter_upwards [conditional_first x y] with w hw
      rw [hw, Kernel.prodMkRight_apply]
    _ = _ := by
      rw [← Measure.map_prod_map _ _ x.measurable_label y.measurable_label,
        integral_fun_fst (fun a => entropy (condDistrib x.X x.label x.μ a) id),
        probReal_univ,one_smul]

theorem first_private (x : Channel.Input n) (a σ q : ℝ) (V : ι → Space n) :
    Channel.row a x (sender₂ σ q V) true true = 2 / (n:ℝ) *
      (entropyGiven x.μ x.label x.X - entropy (stdGaussian (Space n)) (fun _ => (0 : Space n))) := by
  let y := sender₂ σ q V
  have hf : Measurable (fun z : x.W × ι => a • ((σ * √q) • V z.2)) :=
    ((measurable_of_countable V).comp measurable_snd).const_smul (σ * √q) |>.const_smul a
  have h : Channel.output a x y true true = entropyGiven x.μ x.label x.X :=
    (entropyGiven_translate (μ := x.μ.prod y.μ) (x.measurable_label.prodMap y.measurable_label)
      (x.measurable_X.comp measurable_fst) hf).trans (entropyGiven_first x y)
  rw [Channel.row,first_residual,h]

end Letters.JointList
