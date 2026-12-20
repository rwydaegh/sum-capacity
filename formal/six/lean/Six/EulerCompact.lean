import Six.EulerEndpoint
import Six.FineProfile
import Six.FarCapacity

/-! The two information charges left by a maximizing label have
opposite signs. The coefficient from the moment equation controls
both the label cost and the Gaussian replacement error. -/
noncomputable section
namespace Six.Euler
open Letters Letters.ShiftLaw Label FineInformation Real

variable {n : ℕ} {a b g P q ξ η r δ ρ : ℝ} {α β : Type} [Fintype α] [Fintype β]
    {u v : Word n}

def cleanAt (u : Word n) (p : Split u.p α) (t : ℝ) :=
  p.outputInfo (units (√t) u.X)

theorem cleanAt_one (u : Word n) (p : Split u.p α) : cleanAt u p 1 = p.outputInfo u.X := by
  rw [cleanAt,sqrt_one, show units 1 u.X = u.X by funext i; simp [units]]

def fineRow (u v : Word n) (p : Split u.p α) (p' : Split v.p β)
    (a g q ξ η r ρ : ℝ) : Row where
  e := u.err p q
  D := u.condD p 1 q
  E := u.pairD v p p' a g q
  input := p.inputInfo
  clean := p.outputInfo u.X
  other := p.outputInfo u.X
  ell := 0
  extra := cleanAt u p (1+ξ) - p.outputInfo u.X + 4/ξ*u.condD p r q +
    576*(g+η+ρ)*g*u.pairD v p p' a g q

theorem Window.fine_penalty (w : Window g P q ξ η r δ ρ)
    (u v : Word n) (p : Split u.p α) (p' : Split v.p β) (a : ℝ)
    (hc : Competition (cleanAt u p) (fun s => u.condD p s q) (mmse u p) p.inputInfo q r δ) :
    penalty g q (fineRow u v p p' a g q ξ η r ρ) ≤
      (4+4/ξ)*weight g q*u.condD p r q +
        (576*(g+η+ρ)-1)*u.pairD v p p' a g q := by
  have hp : Profile (cleanAt u p) (fun s => u.condD p s q) (mmse u p) :=
    profile u p w.pos.le w.one
  have hl := FineInformation.loss hp hc w.hr w.heat_small w.hd w.gap w.gap_small w.one
  have hξ := w.gap
  have hg := w.hg
  have hη := hg.trans_le w.small
  have hρ := w.hρ
  have hw : 0 ≤ weight g q := le_trans zero_le_one w.weight_ge.1
  have hd := hp.D_nonneg r w.hr
  have hj := hp.b_anti (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by positivity : 0 < 1+ξ))
    (by linarith)
  have he := pairD_nonneg u v p p' a hg w.pos.le
  have hcost := hl.trans (mul_le_mul_of_nonneg_right w.weight_ge.2
    (add_nonneg (sub_nonneg.mpr hj) hd))
  rw [cleanAt_one] at hcost
  have hd1 := condD_anti u p w.pos.le w.hr (by linarith [w.heat_small] : r ≤ 1)
  simp only [penalty,fineRow]
  linarith only [hcost, hd1, mul_le_mul_of_nonneg_left hd1 hw,
    mul_le_mul_of_nonneg_right w.weight_ge.1 hd,
    mul_le_mul_of_nonneg_right w.weight_le (by positivity :
      0 ≤ 576*(g+η+ρ)*u.pairD v p p' a g q)]

theorem Window.fine_bounds (w : Window g P q ξ η r δ ρ)
    (u v : Word n) (p : Split u.p α) (p' : Split v.p β)
    (ha : a^2 = g) (hu : u.energy ≤ n*(g*P)) (hv : v.energy ≤ n*(g*P))
    (hn : ∀ i, NoGain (units (√r) u.X) (1+δ) (p.post i))
    (hn' : ∀ i, NoGain (units (√r) v.X) (1+δ) (p'.post i))
    (hlate : Continuation (cleanAt u p (1+ξ))
      ((u.meanWord p).H (tau g (B g P q) η) - n*log (tau g (B g P q) η))
      ξ ((q+(1+ξ))*u.condD p (1+ξ) q))
    (hpair : PairInfo n) :
    Bounds g P q a u v (fineRow u v p p' a g q ξ η r ρ)
      (fineRow v u p' p b g q ξ η r ρ) := by
  have hq := w.pos
  refine ⟨u.H_join_le v ha w.hg w.power hu hv, ?_, ?_, ?_⟩
  · simp only [fineRow]
    rw [u.H_own p (by positivity : 0 < 1+q)]
    ring
  · simpa only [fineRow, mul_zero, add_zero] using hpair u v p p' ha w.hg w.pos.le
  · have hp : Profile (cleanAt u p) (fun s => u.condD p s q) (mmse u p) :=
      profile u p w.pos.le w.one
    have hh := later hp hlate w.hr w.heat_small w.gap w.gap_small w.tiny
    simp only [fineRow]
    linarith only [w.endpoint u v p p' ha hv hn hn',hh]

theorem Window.fine_total (w : Window g P q ξ η r δ ρ)
    (u v : Word n) (p : Split u.p α) (p' : Split v.p β)
    (ha : a^2 = g) (hb : b^2 = g) (hu : u.energy ≤ n*(g*P)) (hv : v.energy ≤ n*(g*P))
    (hn : ∀ i, NoGain (units (√r) u.X) (1+δ) (p.post i))
    (hn' : ∀ i, NoGain (units (√r) v.X) (1+δ) (p'.post i))
    (hc : Competition (cleanAt u p) (fun s => u.condD p s q) (mmse u p) p.inputInfo q r δ)
    (hc' : Competition (cleanAt v p') (fun s => v.condD p' s q) (mmse v p') p'.inputInfo q r δ)
    (hlate : Continuation (cleanAt u p (1+ξ))
      ((u.meanWord p).H (tau g (B g P q) η) - n*log (tau g (B g P q) η))
      ξ ((q+(1+ξ))*u.condD p (1+ξ) q))
    (hlate' : Continuation (cleanAt v p' (1+ξ))
      ((v.meanWord p').H (tau g (B g P q) η) - n*log (tau g (B g P q) η))
      ξ ((q+(1+ξ))*v.condD p' (1+ξ) q))
    (hpair : PairInfo n) :
    total a b g u v ≤ 2*n*fifth g P := by
  have hw : 0 ≤ weight g q := le_trans zero_le_one w.weight_ge.1
  have hm : Match g P q (fifth g P) := by
    have hq := w.pos
    rw [w.ref] at hq ⊢
    exact fifth_match w.hg w.power hq
  refine total_le hw hm (w.fine_bounds u v p p' ha hu hv hn hn' hlate hpair)
    (w.fine_bounds v u p' p hb hv hu hn' hn hlate' hpair) ?_
  have hξ := w.gap
  have hρ := w.hρ
  have hsum := w.toSmooth.clean_sum u v p p' ha hb w.pos.le w.one w.upper
    (by linarith [w.heat_small]) w.absorb hn hn'
  have he := add_nonneg (pairD_nonneg u v p p' a w.hg w.pos.le)
    (pairD_nonneg v u p' p b w.hg w.pos.le)
  have he' : (4+4/ξ)*weight g q*(u.condD p r q + v.condD p' r q) ≤
      (4+4/ξ)*(2*ρ)*(u.pairD v p p' a g q + v.pairD u p' p b g q) := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (4+4/ξ)*weight g q)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right w.weight_le (mul_nonneg
      (by positivity : 0 ≤ (4+4/ξ)*(2*ρ)) he)]
  linarith only [w.fine_penalty u v p p' a hc, w.fine_penalty v u p' p b hc', he',
    mul_le_mul_of_nonneg_right w.error he]

theorem Window.below (w : Window g P q ξ η r δ ρ) : P ≤ star g := by
  rw [← x_le_cap_iff w.hg, ← w.ref, cap, le_div_iff₀ (by linarith [w.hg] : 0 < 1+g)]
  linarith only [mul_le_mul_of_nonneg_left w.one w.hg.le,w.tiny,w.gap',w.small,w.small']

end Six.Euler
