import Six.EulerDecay
import Six.FarBound
import Six.LabelOptimal

/-! The two descriptions of each word enter the two receivers in
opposite order. All quantities are evaluated on the posteriors of
the original finite laws. -/
noncomputable section
namespace Six.Euler
open Label Real

variable {n : ℕ} {a b g P q R : ℝ} {u v : Word n}

structure Descriptions (u : Word n) where
  α : Type
  [finite : Fintype α]
  fine : Split u.p α
  coarse : Split u.p α

attribute [instance] Descriptions.finite

structure Affordable (s : Descriptions u) : Prop where
  clean : s.fine.outputInfo u.X ≤ s.fine.inputInfo
  coarse : s.coarse.outputInfo u.X ≤ s.fine.outputInfo u.X
  cost : s.coarse.inputInfo + s.fine.inputInfo + u.ell s.fine s.coarse / 32
    ≤ 2*s.fine.outputInfo u.X
  ell : 0 ≤ u.ell s.fine s.coarse

def farRow (s : Descriptions u) (t : Descriptions v) (a g P q : ℝ) : Row where
  e := u.err s.fine q
  D := u.condD s.fine 1 q
  E := u.pairD v s.fine t.coarse a g q
  input := s.fine.inputInfo
  clean := s.fine.outputInfo u.X
  other := s.coarse.inputInfo
  ell := u.ell s.fine s.coarse
  extra := u.ell s.fine s.coarse/B g P q + s.coarse.inputInfo - s.fine.outputInfo u.X

theorem coarse_comparison (h : Far g P q) (ha : a^2 = g)
    {s : Descriptions u} {t : Descriptions v}
    (hs : Affordable s) (ht : Affordable t)
    (hj : ∀ i, Sharp (u.fiber s.fine i) q) :
    Coarse g P q (farRow s t a g P q) (farRow t s b g P q) := by
  refine ⟨hs.clean, ?_, rfl, condD_nonneg u s.fine h.pos.le one_pos, hs.ell, ?_⟩
  · simp only [farRow]
    linarith only [hs.cost]
  have hg := h.hg
  have hq := h.pos
  exact (early_split u s.fine hq h.one (by positivity) h.heat hj).trans
    (sub_le_iff_le_add.mp (u.far_replace v s.fine t.fine t.coarse ha hg hq ht.coarse))

theorem err_change {α β : Type} [Fintype α] [Fintype β]
    (s : Split u.p α) (t : Split u.p β) (q : ℝ) :
    u.err t q = u.err s q + u.ell s t := by
  unfold Word.ell Word.err
  ring

theorem scaled_energy (hg : 0 < g) (hv : v.energy ≤ n*(g*P)) (q : ℝ) :
    g*v.energy ≤ n*(B g P q - q - g) := by
  unfold B
  linarith only [mul_le_mul_of_nonneg_left hv hg.le]

end Six.Euler
