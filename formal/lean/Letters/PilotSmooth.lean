import Letters.PilotRows
import Letters.PilotNoise
import Letters.PilotJitter
import Letters.PilotPhysical
import Letters.PilotBasic
import Letters.GaussianInputs
import Letters.JoinInput

/-! Smoothing the two components of a pilot letter. Each revealed label
contains the common Gaussian perturbation. After subtracting the known
shifts, the remaining perturbation has variance t times the squared
coefficient norm and is independent of every revealed component. -/
noncomputable section

namespace Letters.Pilot
open MeasureTheory ProbabilityTheory Channel FourProfiles Real Smoothed

variable {n : ℕ}

namespace Perturbation
open Channel.GaussianInputs Channel.Concatenation

def pair (n : ℕ) := (stdGaussian (Space n)).prod (stdGaussian (Space n))

instance pair_prob : IsProbabilityMeasure (pair n) := by unfold pair; infer_instance

def reveal (u : Bool) (z : Seed n) := if u then z.1 else (0 : Space n)

def blend (a b : ℝ) (z : Seed n) := a • z.1 + b • z.2

theorem reveal_meas (u : Bool) : Measurable (reveal (n := n) u) := by
  cases u
  · exact measurable_const
  · exact measurable_fst

private theorem scale_standard (a : ℝ) :
    MeasurePreserving (fun z : Space n => a • z) (stdGaussian (Space n)) (normal n (a^2)) := by
  have he : normal n 1 = stdGaussian (Space n) := by simp [normal]
  simpa only [he,mul_one] using (scale (n := n) a zero_le_one)

private theorem add_normal {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    MeasurePreserving (fun z : Seed n => z.1 + z.2)
      ((normal n p).prod (normal n q)) (normal n (p+q)) := by
  have he : mix (n := n) 1 = fun z : Seed n => z.1 + z.2 := by funext z; simp [mix]
  simpa only [he,one_pow,one_mul] using (mix_law (n := n) 1 hp hq)

theorem blend_law (a b : ℝ) : MeasurePreserving (blend a b) (pair n) (normal n (a^2+b^2)) :=
  (add_normal (sq_nonneg a) (sq_nonneg b)).comp
    ((scale_standard a).prod (scale_standard b))

/-- If the first perturbation is visible, its coefficient in the
remaining signal is zero. Otherwise the label is constant. -/
theorem seed_law (u : Bool) (a b : ℝ) (hu : u = true → a = 0) :
    MeasurePreserving (fun w : Seed n => (reveal u w, blend a b w)) (pair n)
      (((pair n).map (reveal u)).prod (normal n (a^2+b^2))) := by
  have hi : IndepFun (reveal u) (blend a b) (pair n) := by
    cases u
    · exact (indepFun_const_right (blend (n := n) a b) (0 : Space n)).symm
    · rw [hu rfl]
      have he : blend (n := n) 0 b = fun w : Seed n => b • w.2 := by funext w; simp [blend]
      rw [he]
      exact indepFun_prod measurable_id (measurable_id.const_smul b)
  have hr := (reveal_meas (n := n) u).measurePreserving (pair n)
  have hb := blend_law (n := n) a b
  exact ⟨hr.measurable.prodMk hb.measurable,
    ((indepFun_iff_hasLaw_prodMk_prod hr.hasLaw hb.hasLaw).mp hi).map_eq⟩

def shown (u v : Bool) : Seed n × Seed n → Seed n := Prod.map (reveal u) (reveal v)

def jitter (t : ℝ) (z : Coeff) (w : Seed n × Seed n) :=
  √t • (blend (z 0) (z 1) w.1 + blend (z 2) (z 3) w.2)

private theorem jitter_law {t : ℝ} (ht : 0 ≤ t) (u v : Bool) (z : Coeff)
    (hu : u = true → z 0 = 0) (hv : v = true → z 2 = 0) :
    let μ := (pair n).prod (pair n)
    MeasurePreserving (fun w => (shown u v w,jitter t z w)) μ
      ((μ.map (shown u v)).prod (normal n (t * energy z))) := by
  let p := z 0 ^ 2 + z 1 ^ 2
  let q := z 2 ^ 2 + z 3 ^ 2
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have he : energy z = p + q := by
    simp only [energy,Fin.sum_univ_succ,p,q]
    norm_num
    ring
  have ha : MeasurePreserving (fun w : Seed n => √t • (w.1 + w.2))
      ((normal n p).prod (normal n q)) (normal n (t * energy z)) := by
    have h := (scale (n := n) (√t) (add_nonneg hp hq)).comp (add_normal hp hq)
    rw [sq_sqrt ht,← he] at h
    exact h
  have hx := seed_law (n := n) u (z 0) (z 1) hu
  have hy := seed_law (n := n) v (z 2) (z 3) hv
  dsimp only [shown]
  rw [← Measure.map_prod_map _ _ (reveal_meas u) (reveal_meas v)]
  exact ((MeasurePreserving.id _).prod ha).comp
    ((regroup_law _ _ _ _).comp (hx.prod hy))

section Recode

variable {W U : Type} [MeasurableSpace W] [MeasurableSpace U]

/-- Separate the original label from the fresh Gaussian part of the
label, using zero whenever the latter is hidden. -/
private def separate : ((W × Space n) ⊕ Unit) → (W ⊕ Unit) × Space n :=
  Sum.elim (fun p => (Sum.inl p.1,p.2)) (fun _ => (Sum.inr (),0))

private def reassemble : (W ⊕ Unit) × Space n → ((W × Space n) ⊕ Unit) :=
  Sum.map id Prod.fst ∘ MeasurableEquiv.sumProdDistrib W Unit (Space n)

private theorem separate_meas : Measurable (separate (W := W) (n := n)) :=
  ((measurable_inl.comp measurable_fst).prodMk measurable_snd).sumElim measurable_const

private theorem reassemble_meas : Measurable (reassemble (W := W) (n := n)) :=
  (measurable_id.sumMap measurable_fst).comp (MeasurableEquiv.measurable _)

private def splitLabels :
    ((W × Space n) ⊕ Unit) × ((U × Space n) ⊕ Unit) →
      ((W ⊕ Unit) × (U ⊕ Unit)) × Seed n :=
  regroup ∘ Prod.map separate separate

private def joinLabels :
    ((W ⊕ Unit) × (U ⊕ Unit)) × Seed n →
      ((W × Space n) ⊕ Unit) × ((U × Space n) ⊕ Unit) :=
  Prod.map reassemble reassemble ∘ regroup

private theorem splitLabels_meas : Measurable (splitLabels (W := W) (U := U) (n := n)) :=
  measurable_regroup.comp (separate_meas.prodMap separate_meas)

private theorem joinLabels_meas : Measurable (joinLabels (W := W) (U := U) (n := n)) :=
  (reassemble_meas.prodMap reassemble_meas).comp measurable_regroup

private theorem join_split : Function.LeftInverse (joinLabels (W := W) (U := U) (n := n))
    splitLabels := by
  rintro ⟨⟨w,z⟩ | ⟨⟩,⟨v,t⟩ | ⟨⟩⟩ <;> rfl

end Recode

variable (x y : Parts n) (t : ℝ) (u v : Bool) (z : Coeff)

private theorem separate_labels :
    splitLabels ∘ labels (x.smoothParts t) (y.smoothParts t) u v =
      (Prod.map (labels x y u v) (shown u v)) ∘ regroup := by
  funext w
  cases u <;> cases v <;> rfl

private theorem separate_signal :
    Pilot.signal (x.smoothParts t) (y.smoothParts t) z =
      (fun w : (x.Ω × y.Ω) × Seed n × Seed n =>
        Pilot.signal x y z w.1 + jitter t z w.2) ∘ regroup := by
  funext w
  change (z 0 • (x.M w.1.1 + √t • w.1.2.1) + z 1 • (x.V w.1.1 + √t • w.1.2.2)) +
    (z 2 • (y.M w.2.1 + √t • w.2.2.1) + z 3 • (y.V w.2.1 + √t • w.2.2.2)) =
      Pilot.signal x y z (w.1.1,w.2.1) + jitter t z (w.1.2,w.2.2)
  simp only [jitter,blend,Pilot.signal,Parts.combo,smul_add,
    smul_smul,mul_comm (√t)]
  abel

theorem shown_meas (u v : Bool) : Measurable (shown (n := n) u v) :=
  (reveal_meas u).prodMap (reveal_meas v)

theorem jitter_meas (t : ℝ) (z : Coeff) : Measurable (jitter (n := n) t z) := by
  unfold jitter blend
  fun_prop

/-- Regroup the independent factors by their roles in the conditional
entropy. Both the label and the signal undergo the same change of variables. -/
theorem regroup_entropy :
    entropyGiven ((x.smoothParts t).μ.prod (y.smoothParts t).μ)
      (labels (x.smoothParts t) (y.smoothParts t) u v)
      (Pilot.signal (x.smoothParts t) (y.smoothParts t) z) =
    entropyGiven ((x.μ.prod y.μ).prod ((pair n).prod (pair n)))
      (Prod.map (labels x y u v) (shown u v))
      (fun w => Pilot.signal x y z w.1 + jitter t z w.2) := by
  have he := relabel (labels_meas (x.smoothParts t) (y.smoothParts t) u v)
    (signal_meas (x.smoothParts t) (y.smoothParts t) z)
    (signal_int (x.smoothParts t) (y.smoothParts t) z)
    splitLabels_meas joinLabels_meas join_split
  erw [← he,separate_labels x y t u v,separate_signal x y t z]
  exact transfer (regroup_law x.μ (pair n) y.μ (pair n))
    ((labels_meas x y u v).prodMap (shown_meas u v))
    (((signal_meas x y z).comp measurable_fst).add ((jitter_meas t z).comp measurable_snd))

end Perturbation

open Perturbation

/-- Apply the original input map to the two perturbed components, with
the perturbed predictor determined by the enlarged label. -/
def Parts.smooth (x : Parts n) (c l t : ℝ) : Input n := (x.smoothParts t).raw c l

theorem smooth_entropy (x y : Parts n) {t : ℝ} (ht : 0 ≤ t) (u v : Bool) (z : Coeff)
    (hu : u = true → z 0 = 0) (hv : v = true → z 2 = 0) :
    entropyGiven ((x.smoothParts t).μ.prod (y.smoothParts t).μ)
      (labels (x.smoothParts t) (y.smoothParts t) u v)
      (signal (x.smoothParts t) (y.smoothParts t) z) =
    (n:ℝ) / 2 * log (1+t*energy z) +
      entropyGiven (x.μ.prod y.μ) (labels x y u v)
        (fun w => (√(1+t*energy z))⁻¹ • signal x y z w) := by
  let ν := (pair n).prod (pair n)
  have hj := jitter_law (n := n) ht u v z hu hv
  have hb : HasLaw (shown u v) (ν.map (shown u v)) ν :=
    ⟨(shown_meas u v).aemeasurable,rfl⟩
  let : IsProbabilityMeasure (ν.map (shown u v)) :=
    (Measure.isProbabilityMeasure_map_iff hb.aemeasurable).mpr inferInstance
  have hg : HasLaw (jitter t z) (GaussianInputs.normal n (t * energy z)) ν :=
    measurePreserving_snd.hasLaw.fun_comp hj.hasLaw
  have hind : IndepFun (shown u v) (jitter t z) ν :=
    (indepFun_iff_hasLaw_prodMk_prod hb hg).mpr hj.hasLaw
  rw [regroup_entropy]
  exact entropyGiven_noise_label (labels_meas x y u v) (signal_meas x y z) (signal_int x y z)
    (shown_meas u v) (jitter_meas t z) (mul_nonneg ht (energy_nonneg _)) hg.map_eq hind

/-- The measured entropy of the smoothed input equals the profile at
the physical coefficients after each known shift has been removed. -/
theorem smooth_H (x y : Parts n) {t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (u v : Bool) (z : Coeff)
    (hu : u = true → z 0 = 0) (hv : v = true → z 2 = 0) :
    H ((x.smoothParts t).μ.prod (y.smoothParts t).μ)
      (labels (x.smoothParts t) (y.smoothParts t) u v)
      (signal (x.smoothParts t) (y.smoothParts t) z) 1 =
    physical (profile t x y) (idx u v) z := by
  rw [physical_eq x y ht,H,H]
  simp only [log_one,zero_add,sqrt_one,inv_one,one_smul]
  rw [smooth_entropy x y ht u v z hu hv]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem smooth_coeff (x y : Parts n) (c d l m t : ℝ) (u v : Bool)
    (hn : 0 < n) (ht : 0 ≤ t) :
    H ((x.smoothParts t).μ.prod (y.smoothParts t).μ)
      (labels (x.smoothParts t) (y.smoothParts t) u v)
      (signal (x.smoothParts t) (y.smoothParts t) (coeff c d l m u v)) 1 =
    physical (profile t x y) (idx u v) (coeff c d l m u v) :=
  smooth_H x y hn ht u v _ (fun h => by simp [coeff,h]) (fun h => by simp [coeff,h])

/-- The two new standard Gaussian vectors each contribute t before the
physical amplitudes are applied. -/
theorem smooth_power (x : Parts n) (c l t : ℝ) (hn : 0 < n) (ht : 0 ≤ t) :
    (x.smooth c l t).power = c^2 * (x.p + t + (τ l)^2 * (x.q + t)) := by
  rw [Parts.smooth,raw_power,x.smoothParts_p hn ht,x.smoothParts_q hn ht]

/-- Every decoding bound of the smoothed inputs is a difference of two
profile evaluations. The physical gain a may be signed or zero. -/
theorem smooth_row (x y : Parts n) (a c c' l m t : ℝ) (u v : Bool)
    (hn : 0 < n) (ht : 0 ≤ t) :
    Channel.row a (x.smooth c l t) (y.smooth c' m t) u v =
      (test c (a*c') l m u v).eval (profile t x y) :=
  (raw_row (x.smoothParts t) (y.smoothParts t) a c c' l m u v).trans
    (congrArg₂ (· - ·) (smooth_coeff x y c (a*c') l m t u v hn ht)
      (smooth_coeff x y 0 (a*c') l m t false true hn ht))


end Letters.Pilot
