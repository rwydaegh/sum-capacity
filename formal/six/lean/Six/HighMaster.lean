import Six.HighUniform

/-! # The uniform comparison on the calibrated range -/

noncomputable section
namespace Six

open Filter FrameParameters SyncJoin
open scoped Topology

theorem master_of_measurements
    (h : ∀ {B R : ℝ} {C : Setup.Calibration B R} (z : Setup.Schedule C) (q : z.Price),
      Setup.Caps C.base Setup.fixedBand → z.Long → q.N ≤ z.M →
      ∀ a : Choice (z.data q), TerminalRows.Measurements z q a) :
    Joins.Master := by
  obtain ⟨G,hG,hb,⟨C⟩⟩ := Setup.fixed_calibration
  obtain ⟨z⟩ := Setup.schedule C
  obtain ⟨u,hl,q,hq⟩ := z.enlarge
  obtain ⟨a⟩ := FrameParameters.choose (u.data q)
  let A := a.priced 0
  have he := h u q (Setup.caps C hG hb) hl hq A
  have he' := TerminalRows.ready_for_entropy u q A he
  have hc := TerminalRows.changes_of_estimates A u.hT.le (a.priced_low 0) (a.priced_weak 0) he'
  have hf := FrameParameters.sufficient A (hc.mono fun _ hh => FrameResidual.estimates A
    (TerminalRows.estimates A u.hT.le (TerminalRows.changes_suffice A u.hT.le hh)))
  have hi := FrameBridge.components A.k A.b A.m (le_refl (1/100 : ℝ))
    (hf.mono fun _ hh => FrameClean.hypotheses A.k A.b A.m hh)
  obtain ⟨d,hd,hinputs⟩ := Comparison.TwoRows.inputs A.k A.b A.m A.terminal
    (by norm_num : (0:ℝ) < 1/100) hi
  exact Comparison.joins_master A.k A.angle A.absorb hd hinputs

end Six
