import Six.SyncComplement

/-! The measured transport cost can be smaller than its row budget.
Increasing that allowance preserves the finite estimates and their
limits. -/

noncomputable section
namespace Six.MeanDegrade

open Real SyncComplement Filter

variable {b : Base} {r : Margin b} {ε : ℝ} {a : Accuracy r ε}
    {I T P H D U W D' : ℝ}

theorem allowance (w : Witness a I T P H D U W) (h : D ≤ D') :
    Nonempty (Witness a I T P H D' U W) := by
  refine ⟨⟨w.path,w.x,w.heated,1,r.c₀/8,w.I,w.control,w.signed,w.orthogonal,w.energy,
    w.marginal,w.power,w.hot,w.centered.trans h,?_,?_,?_,?_,w.degrade,w.gain,w.window⟩⟩
  · exact w.covariance.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub h le_rfl) (mul_nonneg zero_le_two b.hK)))
  · refine w.decouple.trans (add_le_add le_rfl ?_)
    rw [one_pow,div_one,← div_mul_eq_mul_div]
    exact mul_le_mul w.smoothing h (w.x.hE.trans w.centered)
      (div_nonneg r.hc.le (by norm_num))
  · rw [one_pow,div_one]
  · exact w.label.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h zero_le_two) a.hK.le))

theorem enlarge (w : Approximation a I T P H D U W) (h : D ≤ D') :
    Nonempty (Approximation a I T P H D' U W) := by
  have he := w.energy_limit.add_const (D'-D)
  rw [show D + (D'-D) = D' by ring] at he
  refine ⟨⟨w.startLimit,w.entry,w.exit,w.hot,(fun t => w.energy t+(D'-D)),w.covSq,w.marginal,
    w.start_le,w.entry_limit,w.exit_limit,w.hot_limit,he,w.cov_limit,w.marginal_limit,?_⟩⟩
  filter_upwards [w.finite] with t ht
  obtain ⟨z⟩ := ht
  exact allowance z (le_add_of_nonneg_right (sub_nonneg.mpr h))

end Six.MeanDegrade
