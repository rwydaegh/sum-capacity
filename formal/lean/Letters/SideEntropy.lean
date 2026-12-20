import Letters.ConditionalShift

/-! Disintegrate Gaussian mixture entropy along an orthogonal split.
Retaining an independent noisy copy of the inactive block changes only the
active coordinates of the centers in the entropy difference. -/

noncomputable section
namespace Letters.ShiftLaw
open Real MeasureTheory Entropy WithLp Finset

variable {ι κ E F H : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : F ≃ₗᵢ[ℝ] WithLp 2 (H × E))

/-- Orthogonal projection onto the active coordinates, in the ambient space. -/
def projectActive (w : F) : F := U.symm (toLp 2 (0, active U w))

theorem active_projectActive (w : F) : active U (projectActive U w) = active U w := by
  change (U (U.symm (toLp 2 (0, active U w)))).ofLp.2 = _
  rw [U.apply_symm_apply]

theorem inactive_projectActive (w : F) : inactive U (projectActive U w) = 0 := by
  change (U (U.symm (toLp 2 (0, active U w)))).ofLp.1 = _
  rw [U.apply_symm_apply]

private theorem atom_snd (p : Law ι) (q : Law κ) (z : κ → E) (i : ι) (j : κ) (y : E) :
    atom (mix p q) (z ∘ Prod.snd) (i,j) y = p.prob i * atom q z j y := by
  simp only [atom, Score.component, weight, mix, Function.comp_apply]
  ring

private theorem pdf_snd (p : Law ι) (q : Law κ) (z : κ → E) (y : E) :
    pdf (mix p q) (z ∘ Prod.snd) y = pdf q z y := by
  change (∑ ij, atom (mix p q) (z ∘ Prod.snd) ij y) = ∑ j, atom q z j y
  rw [Fintype.sum_prod_type]
  simp_rw [atom_snd, ← mul_sum, ← sum_mul, p.total, one_mul]

theorem scaledPdf_snd (s : ℝ) (p : Law ι) (q : Law κ) (z : κ → E) :
    scaledPdf s (mix p q) (z ∘ Prod.snd) = scaledPdf s q z := by
  funext y
  change pdf (mix p q) (units s z ∘ Prod.snd) _ / _ = _
  rw [pdf_snd]
  rfl

theorem sideWeights_snd (s : ℝ) (p : Law ι) (q : Law κ) (z : κ → E) (y : E) :
    sideWeights s (mix p q) (z ∘ Prod.snd) y = mix p (sideWeights s q z y) := by
  have he : (sideWeights s (mix p q) (z ∘ Prod.snd) y).prob =
      (mix p (sideWeights s q z y)).prob := by
    funext ⟨i,j⟩
    change atom (mix p q) (units s z ∘ Prod.snd) (i,j) (s⁻¹ • y) /
      pdf (mix p q) (units s z ∘ Prod.snd) (s⁻¹ • y) = _
    rw [pdf_snd, atom_snd, mul_div_assoc]
    rfl
  have h : ∀ a b : Law (ι × κ), a.prob = b.prob → a = b := by
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ (hab : a = b)
    cases hab
    rfl
  exact h _ _ he

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

theorem integrable_scaledPdf_loss (hs : 0 < s) (q : Law κ) (z : κ → E) :
    Integrable (fun y => scaledPdf s q z y * -log (scaledPdf s q z y)) := by
  let c := log (s ^ Module.finrank ℝ E)
  let x := units s z
  have hi := ((integrable_pdf_loss q x x).add ((integrable_pdf q x).mul_const c)).comp_smul
    (inv_ne_zero hs.ne')
  refine (hi.div_const (s ^ Module.finrank ℝ E)).congr (ae_of_all _ fun y => ?_)
  dsimp only [scaledPdf, loss, c, x, Pi.add_apply]
  rw [log_div (pdf_pos _ _ _).ne' (pow_pos hs _).ne']
  ring

theorem sideLaw_snd (s : ℝ) (p : Law ι) (q : Law κ) (z : κ → E) :
    sideLaw s (mix p q) (z ∘ Prod.snd) = sideLaw s q z := by
  rw [sideLaw, scaledPdf_snd]
  rfl


private theorem entropy_slice (hs : 0 < s) (q : Law κ) (z : κ → E) {r : ℝ} (hr : 0 < r) :
    (∫ x, r * scaledPdf s q z x * -log (r * scaledPdf s q z x)) =
      r * -log r + r * scaledEntropy s q z := by
  have hi := integrable_of_integral_eq_one (integral_scaledPdf hs q z)
  have he (x : E) : r * scaledPdf s q z x * -log (r * scaledPdf s q z x) =
      scaledPdf s q z x * (r * -log r) +
      r * (scaledPdf s q z x * -log (scaledPdf s q z x)) := by
    rw [log_mul hr.ne' (scaledPdf_pos hs _ _ _).ne']
    ring
  simp_rw [he]
  rw [integral_add (hi.mul_const _) ((integrable_scaledPdf_loss hs q z).const_mul r),
    integral_mul_const, integral_scaledPdf hs, one_mul, integral_const_mul]
  rfl

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private theorem split_aux (hs : 0 < s) (q : Law κ) (v : κ → F) :
    Integrable (fun y =>
      scaledEntropy s (sideWeights s q (inactive U ∘ v) y) (active U ∘ v))
      (sideLaw s q (inactive U ∘ v)) ∧
    scaledEntropy s q v = scaledEntropy s q (inactive U ∘ v) +
      ∫ y, scaledEntropy s (sideWeights s q (inactive U ∘ v) y) (active U ∘ v)
        ∂sideLaw s q (inactive U ∘ v) := by
  let e := (MeasurableEquiv.toLp 2 (H × E)).trans U.symm.toMeasurableEquiv
  have he : MeasurePreserving e := U.symm.measurePreserving.comp (volume_preserving_toLp H E)
  let f := fun w => scaledPdf s q v w * -log (scaledPdf s q v w)
  have hi : Integrable (f ∘ e) (volume.prod volume) :=
    he.integrable_comp_of_integrable (integrable_scaledPdf_loss hs q v)
  let b := inactive U ∘ v
  let z := active U ∘ v
  let g := fun y => scaledEntropy s (sideWeights s q b y) z
  have hpdf (y : H) (x : E) : scaledPdf s q v (e (y,x)) =
      scaledPdf s q b y * scaledPdf s (sideWeights s q b y) z x :=
    (jointPdf_split U s q v y x).symm.trans (jointPdf_factor s q z b y x)
  have hslice (y : H) : (∫ x, (f ∘ e) (y,x)) =
      scaledPdf s q b y * -log (scaledPdf s q b y) + scaledPdf s q b y * g y := by
    simp only [Function.comp_apply, f, hpdf]
    exact entropy_slice hs _ _ (scaledPdf_pos hs _ _ _)
  have hb := integrable_scaledPdf_loss hs q b
  have hg : Integrable (fun y => scaledPdf s q b y * g y) := by
    refine (hi.integral_prod_left.sub hb).congr (ae_of_all _ fun y => ?_)
    rw [Pi.sub_apply, hslice, add_sub_cancel_left]
  have hm : Continuous (scaledPdf s q b) := by
    unfold scaledPdf Entropy.pdf Score.density Score.component
    fun_prop
  constructor
  · change Integrable g (sideLaw s q b)
    rw [sideLaw, Empirical.output, integrable_withDensity_iff_integrable_smul'
      hm.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (scaledPdf_pos hs _ _ _).le, smul_eq_mul] using hg
  · change (∫ w, f w) = scaledEntropy s q b + ∫ y, g y ∂sideLaw s q b
    have hprod : (∫ w, f w) = ∫ y, ∫ x, (f ∘ e) (y,x) :=
      (he.integral_comp' f).symm.trans (integral_prod (f ∘ e) hi)
    rw [hprod, sideLaw, Empirical.output,
      integral_withDensity_eq_integral_toReal_smul hm.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [hslice, ENNReal.toReal_ofReal (scaledPdf_pos hs _ _ _).le, smul_eq_mul]
    rw [integral_add hb hg]
    rfl

/-- The conditional entropy is integrable even when the posterior includes
zero weights or one of the coordinate spaces has dimension zero. -/
theorem integrable_sideEntropy (hs : 0 < s) (q : Law κ) (v : κ → F) :
    Integrable (fun y =>
      scaledEntropy s (sideWeights s q (inactive U ∘ v) y) (active U ∘ v))
      (sideLaw s q (inactive U ∘ v)) :=
  (split_aux U hs q v).1

/-- The inactive marginal entropy plus the average active conditional entropy. -/
theorem scaledEntropy_split (hs : 0 < s) (q : Law κ) (v : κ → F) :
    scaledEntropy s q v = scaledEntropy s q (inactive U ∘ v) +
      ∫ y, scaledEntropy s (sideWeights s q (inactive U ∘ v) y) (active U ∘ v)
        ∂sideLaw s q (inactive U ∘ v) :=
  (split_aux U hs q v).2


omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
     [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem scaledEntropy_snd (s : ℝ) (p : Law ι) (q : Law κ) (z : κ → E) :
    scaledEntropy s (mix p q) (z ∘ Prod.snd) = scaledEntropy s q z := by
  rw [scaledEntropy, scaledPdf_snd]
  rfl

private theorem split_projected (hs : 0 < s) (p : Law ι) (x : ι → F) (q : Law κ) (v : κ → F) :
    Integrable (fun y =>
      scaledEntropy s (mix p (sideWeights s q (inactive U ∘ v) y))
        (clouds (active U ∘ v) (active U ∘ x) 1))
      (sideLaw s q (inactive U ∘ v)) ∧
    scaledEntropy s (mix p q) (fun ij => v ij.2 + projectActive U (x ij.1)) =
      scaledEntropy s q (inactive U ∘ v) +
      ∫ y, scaledEntropy s (mix p (sideWeights s q (inactive U ∘ v) y))
        (clouds (active U ∘ v) (active U ∘ x) 1) ∂sideLaw s q (inactive U ∘ v) := by
  let c := fun ij : ι × κ => v ij.2 + projectActive U (x ij.1)
  have hb : inactive U ∘ c = (inactive U ∘ v) ∘ Prod.snd := by
    funext ij
    simp only [c, Function.comp_apply, map_add, inactive_projectActive, add_zero]
  have hz : active U ∘ c = clouds (active U ∘ v) (active U ∘ x) 1 := by
    funext ij
    simp only [c, Function.comp_apply, map_add, active_projectActive, clouds, one_smul]
  have h := split_aux U hs (mix p q) c
  simp only [hb, hz, scaledEntropy_snd, sideLaw_snd, sideWeights_snd] at h
  exact h

theorem integrable_observedInfo (hs : 0 < s) (p : Law ι) (x : ι → F) (q : Law κ) (v : κ → F) :
    Integrable (fun y => scaledInfo s p (sideWeights s q (inactive U ∘ v) y)
      (active U ∘ v) (active U ∘ x)) (sideLaw s q (inactive U ∘ v)) := by
  simp_rw [scaledInfo_entropy hs]
  exact (split_projected U hs p x q v).1.sub (integrable_sideEntropy U hs q v)

/-- The inactive observation has the same marginal in both entropies.
Only the active block of the centers moves. -/
theorem observedInfo_entropy (hs : 0 < s) (p : Law ι) (x : ι → F) (q : Law κ) (v : κ → F) :
    observedInfo U s p x q v =
      scaledEntropy s (mix p q) (fun ij => v ij.2 + projectActive U (x ij.1)) -
      scaledEntropy s q v := by
  obtain ⟨hi, he⟩ := split_projected U hs p x q v
  obtain ⟨hi', he'⟩ := split_aux U hs q v
  rw [observedInfo, he, he', add_sub_add_left_eq_sub]
  simp_rw [scaledInfo_entropy hs]
  exact integral_sub hi hi'

/-- The extra observation converts the conditional shift problem to
an ordinary shift problem in the full ambient space. -/
theorem observedInfo_eq_scaledInfo (hs : 0 < s) (p : Law ι) (x : ι → F)
    (q : Law κ) (v : κ → F) :
    observedInfo U s p x q v = scaledInfo s p q v (projectActive U ∘ x) := by
  rw [observedInfo_entropy U hs, scaledInfo_entropy hs]
  have hc : clouds v (projectActive U ∘ x) 1 =
      (fun ij : ι × κ => v ij.2 + projectActive U (x ij.1)) := by
    funext ij
    simp only [clouds, one_smul, Function.comp_apply]
  rw [hc]

end Letters.ShiftLaw
