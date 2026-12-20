import Letters.Pilot

/-! Measurability and finite energy for arbitrary pilot coefficients.
The two masks keep the same label spaces in all four cases. -/

noncomputable section

namespace Letters.Pilot

open MeasureTheory Channel FourProfiles

variable {n : ℕ}

theorem Parts.combo_meas (x : Parts n) (a b : ℝ) : Measurable (x.combo a b) :=
  (x.mM.const_smul a).add (x.mV.const_smul b)

theorem Parts.combo_mem (x : Parts n) (a b : ℝ) : MemLp (x.combo a b) 2 x.μ := by
  have hm := (memLp_two_iff_integrable_sq_norm x.mM.aestronglyMeasurable).mpr x.iM
  have hv := (memLp_two_iff_integrable_sq_norm x.mV.aestronglyMeasurable).mpr x.iV
  exact (hm.const_smul a).add (hv.const_smul b)

theorem signal_meas (x y : Parts n) (z : Coeff) : Measurable (signal x y z) :=
  ((x.combo_meas (z 0) (z 1)).comp measurable_fst).add
    ((y.combo_meas (z 2) (z 3)).comp measurable_snd)

theorem signal_int (x y : Parts n) (z : Coeff) :
    Integrable (fun w => ‖signal x y z w‖ ^ 2) (x.μ.prod y.μ) :=
  (memLp_two_iff_integrable_sq_norm (signal_meas x y z).aestronglyMeasurable).mp
    (((x.combo_mem (z 0) (z 1)).comp_fst y.μ).add ((y.combo_mem (z 2) (z 3)).comp_snd x.μ))

theorem mask_meas {W : Type} [MeasurableSpace W] (u : Bool) : Measurable (mask (W := W) u) := by
  cases u
  · exact measurable_const
  · exact measurable_inl

theorem labels_meas (x y : Parts n) (u v : Bool) : Measurable (labels x y u v) :=
  ((mask_meas u).comp (x.mD.comp measurable_fst)).prodMk
    ((mask_meas v).comp (y.mD.comp measurable_snd))

end Letters.Pilot
