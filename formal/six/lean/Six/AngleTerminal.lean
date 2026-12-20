import Six.FramePilot

/-!
# Terminal word from a pilot and a conditional mean

Put the two blocks in a single Euclidean space, with the normalization
from the change of amplitude. Conditioning can use the pilot noises.
Only the joint law of the message and its own pilot noise is prescribed.
-/

noncomputable section
namespace Six.AngleTerminal

open MeasureTheory ProbabilityTheory Real Letters.Channel
open AngleBridge AngleGeometry Comparison

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Number the two blocks in a single coordinate space. -/
def pack (u : V ι) (w : V κ) : Space (Fintype.card (ι ⊕ κ)) :=
  WithLp.toLp 2 (fun t => Sum.elim (⇑u) (⇑w) ((Fintype.equivFin (ι ⊕ κ)).symm t))

def left (ι κ : Type) [Fintype ι] [Fintype κ] : ι ↪ Fin (Fintype.card (ι ⊕ κ)) :=
  (⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ ι ⊕ κ).trans (Fintype.equivFin _).toEmbedding

lemma select_pack (u : V ι) (w : V κ) : select (left ι κ) (pack u w) = u := by
  ext i
  change Sum.elim (⇑u) (⇑w) ((Fintype.equivFin (ι ⊕ κ)).symm
    (Fintype.equivFin (ι ⊕ κ) (Sum.inl i))) = u i
  rw [Equiv.symm_apply_apply]
  rfl

lemma norm_pack (u : V ι) (w : V κ) : ‖pack u w‖^2 = ‖u‖^2 + ‖w‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [← Equiv.sum_comp (Fintype.equivFin (ι ⊕ κ)) (fun k => (pack u w k)^2),
    Fintype.sum_sum_type]
  simp [pack]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ρ : Measure Ω}

lemma measurable_pack {u : Ω → V ι} {w : Ω → V κ}
    (hu : Measurable u) (hw : Measurable w) : Measurable (fun ω => pack (u ω) (w ω)) := by
  unfold pack
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  refine Measurable.of_eval (fun i => ?_)
  change Measurable (fun ω => Sum.elim (⇑(u ω)) (⇑(w ω))
    ((Fintype.equivFin (ι ⊕ κ)).symm i))
  cases (Fintype.equivFin (ι ⊕ κ)).symm i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

variable {n : ℕ} (x : Word n) (k : Constants) (v : Reference)
    (a : ι → Space n) (m : Ω → x.I) (N : Ω → V ι)

/-- Normalized own-frame pilot. -/
def high (ω : Ω) : V ι :=
  (√(PhasePrice.P0 v.g v.s+k.θ))⁻¹ • (axes x a (m ω) + √k.θ • N ω)

/-- The terminal word before the last independent Gaussian observation. -/
def word (μ : Ω → V κ) (ω : Ω) :=
  pack (high x k v a m N ω) (√(v.g / (v.z-v.g^2*v.r)) • μ ω)

lemma high_measurable (hm : Measurable m) (hN : Measurable N) :
    Measurable (high x k v a m N) := by
  unfold high
  have ha := measurable_of_finite (axes x a)
  fun_prop

lemma high_law (hm : Measurable m) (hN : Measurable N)
    (hj : ρ.map (fun ω => (m ω,N ω)) = x.p.dist.prod (stdGaussian (V ι))) :
    ρ.map (high x k v a m N) = pilot (blockLaw x a) (PhasePrice.P0 v.g v.s) k.θ := by
  have h := pilot_eq_of_joint x a (Function.Embedding.refl ι)
    (P := PhasePrice.P0 v.g v.s) (θ := k.θ) (high_measurable x k v a m N hm hN)
    hm hN hj (ae_of_all _ (fun ω => rfl))
  have he : select (Function.Embedding.refl ι) = id := rfl
  rwa [he, Measure.map_id] at h

lemma high_energy (hm : Measurable m) (hN : Measurable N)
    (hj : ρ.map (fun ω => (m ω,N ω)) = x.p.dist.prod (stdGaussian (V ι))) :
    Integrable (fun ω => ‖high x k v a m N ω‖^2) ρ := by
  have hh := high_measurable x k v a m N hm hN
  change Integrable ((fun z => ‖z‖^2) ∘ high x k v a m N) ρ
  rw [← integrable_map_measure (by fun_prop) hh.aemeasurable, high_law x k v a m N hm hN hj,
    pilot, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact scaled_integrable (heat_energy (integrable_block x a) 1 k.θ_nonneg).1 _

theorem pilot_of_mean [IsProbabilityMeasure ρ]
    (hm : Measurable m) (hN : Measurable N)
    (hj : ρ.map (fun ω => (m ω,N ω)) = x.p.dist.prod (stdGaussian (V ι)))
    {μ : Ω → V κ} (hμ : Measurable μ) (hi : MemLp μ 2 ρ) :
    FrameBridge.Pilot x k v a (terminal (ρ.map (word x k v a m N μ))) := by
  have hw : Measurable (word x k v a m N μ) :=
    measurable_pack (high_measurable x k v a m N hm hN) (hμ.const_smul (√(v.g / (v.z-v.g^2*v.r))))
  have he : Integrable (fun z => ‖z‖^2) (ρ.map (word x k v a m N μ)) := by
    rw [integrable_map_measure (by fun_prop) hw.aemeasurable]
    simp only [Function.comp_def, word, norm_pack]
    have hl := hi.const_smul (√(v.g / (v.z-v.g^2*v.r)))
    exact (high_energy x k v a m N hm hN hj).fun_add
      ((memLp_two_iff_integrable_sq_norm hl.aestronglyMeasurable).mp hl)
  exact ⟨_, left ι κ, _, (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr inferInstance,
    he, pilot_eq_of_joint x a (left ι κ) hw hm hN hj (ae_of_all _ fun _ => select_pack _ _), rfl⟩

/-- An observation experiment includes a label sigma algebra and a list
of axes for the shared signal. Its base space can include independent
randomizations or additional dependent readings. -/
structure Experiment (x : Word n) (ι : Type) [Fintype ι] where
  Ω : Type
  [space : MeasurableSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  msg : Ω → x.I
  noise : Ω → V ι
  msg_meas : Measurable msg
  noise_meas : Measurable noise
  joint : law.map (fun ω => (msg ω,noise ω)) = x.p.dist.prod (stdGaussian (V ι))
  dim : ℕ
  shared : Fin dim → Space n
  labels : MeasurableSpace Ω
  le : labels ≤ space

attribute [instance] Experiment.space Experiment.prob

namespace Experiment

variable {x : Word n} (e : Experiment x ι)

def mean := e.law[axes x e.shared ∘ e.msg | e.labels]

def G (k : Constants) (v : Reference) (a : ι → Space n) :=
  terminal (e.law.map (word x k v a e.msg e.noise e.mean))

theorem pilot (k : Constants) (v : Reference) (a : ι → Space n) :
    FrameBridge.Pilot x k v a (e.G k v a) := by
  have hm : Measurable e.mean := (stronglyMeasurable_condExp.mono e.le).measurable
  have h : MemLp (axes x e.shared ∘ e.msg) 2 e.law := by
    rw [memLp_two_iff_integrable_sq_norm
      ((measurable_of_finite (axes x e.shared)).comp e.msg_meas).aestronglyMeasurable]
    change Integrable ((fun j => ‖axes x e.shared j‖^2) ∘ e.msg) e.law
    rw [← integrable_map_measure (measurable_of_finite _).aestronglyMeasurable
      e.msg_meas.aemeasurable]
    let : IsProbabilityMeasure (e.law.map e.msg) :=
      (Measure.isProbabilityMeasure_map_iff e.msg_meas.aemeasurable).mpr inferInstance
    exact Integrable.of_finite
  exact pilot_of_mean x k v a e.msg e.noise e.msg_meas e.noise_meas e.joint hm
    (h.condExp (by norm_num))

end Experiment

section Shared
open Frames Finset
variable {P Q : Space n →ₗ[ℝ] Space n} (d : Planes.Decomposition P Q) (w : ℝ) (j : Bool)

/-- Indices common to the two high subspaces. -/
def indices := univ.filter fun i => tag d w i = (true,true)

theorem shared_card : Fintype.card (indices d w) = nE d w := by
  rw [Fintype.card_coe, indices, card_filter, nE, Frames.count]

def sharedAxis (i : d.Index) : Space n :=
  if j then second d (partner d w i) else first d w i

/-- The measured shared coordinates, numbered in the same order for both words. -/
def shared (i : Fin (Fintype.card (indices d w))) :=
  sharedAxis d w j ((Fintype.equivFin (indices d w)).symm i).val

theorem shared_power :
    (∑ i, FrameCov.axisPower x (shared d w j i)) =
    ∑ i, if tag d w i = (true,true) then FrameCov.axisPower x (sharedAxis d w j i) else 0 := by
  rw [← Equiv.sum_comp (Fintype.equivFin (indices d w))
    (fun i => FrameCov.axisPower x (shared d w j i))]
  simp only [shared, Equiv.symm_apply_apply]
  rw [← sum_filter]
  exact (indices d w).sum_attach (fun i => FrameCov.axisPower x (sharedAxis d w j i))

/-- Explicit construction using a message, the own-frame Gaussian, a
fresh random seed and a label computed from those three inputs. -/
def experiment {U L : Type} [MeasurableSpace U] [MeasurableSpace L]
    (seed : Measure U) [IsProbabilityMeasure seed]
    (D : (x.I × V (active d w j)) × U → L) (hD : Measurable D) :
    Experiment x (active d w j) where
  Ω := (x.I × V (active d w j)) × U
  law := (x.p.dist.prod (stdGaussian (V (active d w j)))).prod seed
  msg := fun z => z.1.1
  noise := fun z => z.1.2
  msg_meas := measurable_fst.comp measurable_fst
  noise_meas := measurable_snd.comp measurable_fst
  joint := measurePreserving_fst.map_eq
  dim := Fintype.card (indices d w)
  shared := shared d w j
  labels := MeasurableSpace.comap D inferInstance
  le := hD.comap_le

end Shared
end Six.AngleTerminal
