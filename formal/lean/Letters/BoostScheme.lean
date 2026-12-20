import Letters.BoostRows
import Letters.GaussianInputs
import Letters.Capacity
import Letters.Approximation
import Letters.BoostInputs

/-! Raise the two power budgets by a common factor. The Gaussian phases
retain their private powers. The remaining public distribution can first
be replaced by one finite-alphabet pair to arbitrary accuracy. -/
noncomputable section

namespace Letters.Boost

open Real MeasureTheory Averaging Channel Sharp Approximation
open Admission (Covers)

variable {a b g P Q r θ v ε : ℝ} {d : ℕ}

private theorem log_raise {D D' B p c : ℝ} (hd : 0 < D) (hb : D ≤ B)
    (hp : 0 ≤ p) (he : D' = D + p) :
    log D - c + log (1 + p / B) ≤ log D' - c := by
  have hh := log_le_log (show 0 < 1 + p / B from
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hp (hd.le.trans hb)))
    (add_le_add_right (div_le_div_of_nonneg_left hp hd hb) 1)
  have heq : 1 + p / D = D' / D := by rw [he,add_div,div_self hd.ne']
  rw [heq,log_div (by rw [he]; positivity) hd.ne'] at hh
  linarith only [hh]

/-- At fixed private powers the known terms cancel from every increment.
The denominator D in c₂ can be as small as the variance remaining when
the second common message is known. -/
theorem gaussian_rows {u w D : ℝ} (hg : 0 < g) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hp : u ≤ P) (hw : 0 ≤ w) (hq : w ≤ Q) (hD : 1+w+g*P ≤ D) :
    Covers (GaussianRows.rows g ((1+r)*P) ((1+r)*Q) u w)
      (add (GaussianRows.rows g P Q u w)
        {increase g P Q r with c₂ := log (1 + g*(r*P)/D)}) := by
  have hP := hu.trans hp
  have hQ := hw.trans hq
  constructor <;> simp only [GaussianRows.rows,GaussianRows.f,add,increase,increment,
    B₁,B₂,add_zero]
  · exact le_rfl
  · exact log_raise (by positivity) (by gcongr) (by positivity) (by ring)
  · exact log_raise (by positivity) (by gcongr) (by positivity) (by ring)
  · exact log_raise (by positivity) le_rfl (by positivity) (by ring)
  · exact le_rfl
  · exact log_raise (by positivity) (by linarith only [mul_le_mul_of_nonneg_left hp hg.le])
      (by positivity) (by ring)
  · exact log_raise (by positivity) hD (by positivity) (by ring)
  · exact log_raise (by positivity) (by linarith only) (by positivity) (by ring)

private theorem gaussian_phase {u w D : ℝ} (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hp : u ≤ P) (hw : 0 ≤ w) (hq : w ≤ Q)
    (hD : 1+w+g*P ≤ D) (hd : 0 < d) :
    ∃ s ∈ laws a b d, Feasible s ((1+r)*P) ((1+r)*Q) ∧
      Covers (average s) (add (GaussianRows.rows g P Q u w)
        {increase g P Q r with c₂ := log (1 + g*(r*P)/D)}) := by
  have hp' : u ≤ (1+r)*P := hp.trans (le_mul_of_one_le_left (hu.trans hp) (by linarith))
  have hq' : w ≤ (1+r)*Q := hq.trans (le_mul_of_one_le_left (hw.trans hq) (by linarith))
  obtain ⟨x,y,hxy,hx,hy⟩ := GaussianInputs.realize Nat.one_pos ha hb hu hp' hw hq'
  refine ⟨_,single_mem a b x y Nat.one_pos hd,(single_feasible ..).mpr ⟨hx.le,hy.le⟩,?_⟩
  rw [single_average,hxy]
  exact gaussian_rows hg hr hu hp hw hq hD

theorem reference (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g)
    (hP : 0 < P) (hQ : 0 < Q) (hr : 0 ≤ r) (hd : 0 < d) :
    ∃ s ∈ laws a b d, Feasible s ((1+r)*P) ((1+r)*Q) ∧
      Covers (average s) (add (GaussianRows.base g P Q) (baseIncrease g P Q r)) :=
  gaussian_phase ha hb hg hr hP.le le_rfl le_rfl hQ.le (D := 1+g*P) (by simp) hd

theorem reversed (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1)
    (hP : 0 < P) (hQ : 0 < Q) (hr : 0 ≤ r) (hd : 0 < d) :
    ∃ s ∈ laws a b d, Feasible s ((1+r)*P) ((1+r)*Q) ∧
      Covers (average s) (add (GaussianRows.rev g P Q) (increase g P Q r)) := by
  have hw := mul_le_of_le_one_left hQ.le hg1.le
  exact gaussian_phase ha hb hg hr le_rfl hP.le (mul_nonneg hg.le hQ.le) hw
    (D := B₂ g P Q) (by unfold B₂; linarith only [hw]) hd

private def constant (z : ℝ) : Rows := ⟨z,z,z,z,z,z,z,z⟩

private theorem nonnegative {s : Scheme.{0}} (hs : s ∈ laws a b d) :
    Covers (average s) (constant 0) := by
  have h : ∀ᵐ w ∂s.μ, Covers (s.x w) (constant 0) := by
    filter_upwards [hs] with w hw
    obtain ⟨n,_,_,x,y,he,_,_⟩ := hw
    rw [he]
    constructor <;> exact row_nonneg _ _ _ _ _
  exact ⟨integral_nonneg_of_ae (h.mono fun _ hw => hw.a₁),
    integral_nonneg_of_ae (h.mono fun _ hw => hw.b₁),
    integral_nonneg_of_ae (h.mono fun _ hw => hw.c₁),
    integral_nonneg_of_ae (h.mono fun _ hw => hw.d₁),
    integral_nonneg_of_ae (h.mono fun _ hw => hw.a₂),
    integral_nonneg_of_ae (h.mono fun _ hw => hw.b₂),
    integral_nonneg_of_ae (h.mono fun _ hw => hw.c₂),
    integral_nonneg_of_ae (h.mono fun _ hw => hw.d₂)⟩

/-- Clipping four doubled layers by ε costs at most 2ε in ordinary
sum-rate units. Rows with zero capacity remain feasible. -/
private theorem trim {x : Rows} {t : Rates} (hε : 0 ≤ ε)
    (hx : Covers x (constant 0)) (h : (add x (constant ε)).Allows t) :
    ∃ q : Rates, x.Allows q ∧ t.sum ≤ q.sum + 2*ε := by
  have h₁ : (tests t.s₁ t.t₁ t.t₂).Erodes (first x) ε := ⟨h.a₁,h.b₁,h.c₁,h.d₁⟩
  have h₂ : (tests t.s₂ t.t₂ t.t₁).Erodes (second x) ε := ⟨h.a₂,h.b₂,h.c₂,h.d₂⟩
  obtain ⟨ha,hb,hc,hd⟩ := h₁.clipped ⟨hx.a₁,hx.b₁,hx.c₁,hx.d₁⟩
    h.nonneg.s₁ h.nonneg.t₁ h.nonneg.t₂ hε
  obtain ⟨he,hf,hg,hh⟩ := h₂.clipped ⟨hx.a₂,hx.b₂,hx.c₂,hx.d₂⟩
    h.nonneg.s₂ h.nonneg.t₂ h.nonneg.t₁ hε
  refine ⟨⟨clip ε t.s₁,clip ε t.t₁,clip ε t.s₂,clip ε t.t₂⟩,
    ⟨⟨clip_nonneg ..,clip_nonneg ..,clip_nonneg ..,clip_nonneg ..⟩,ha,hb,hc,hd,he,hf,hg,hh⟩,?_⟩
  have hl (z : ℝ) : z - ε ≤ clip ε z := le_max_left _ _
  simp only [Rates.sum]
  linarith only [hl t.s₁,hl t.t₁,hl t.s₂,hl t.t₂]

private theorem capacity_of_scheme {s : Scheme.{0}} {t : Rates}
    (hs : s ∈ laws a b d) (hp : Feasible s P Q) (hP : 0 < P) (hQ : 0 < Q)
    (ht : (average s).Allows t) :
    t.sum ≤ Operational.sumCapacity a b P Q := by
  refine le_trans ?_ (Operational.value_le_capacity a b hP hQ d)
  apply le_csSup (Channel.bddAbove a b d P Q)
  exact ⟨t.pair,subset_closure ⟨s,hs,hp,t,ht,rfl⟩,t.pair_sum⟩

private theorem close_add {x y z w j : Rows}
    (hz : Schedule.Close y z ε) (hw : Covers z w) (hj : Covers x (add y j)) :
    Covers (add x (constant ε)) (add w j) := by
  have hh {X Y Z W J : ℝ} (h₁ : |Y - Z| < ε) (h₂ : W ≤ Z) (h₃ : Y + J ≤ X) :
      W + J ≤ X + ε := by linarith only [(abs_lt.mp h₁).1,h₂,h₃]
  exact ⟨hh hz.a₁ hw.a₁ hj.a₁,hh hz.b₁ hw.b₁ hj.b₁,
    hh hz.c₁ hw.c₁ hj.c₁,hh hz.d₁ hw.d₁ hj.d₁,
    hh hz.a₂ hw.a₂ hj.a₂,hh hz.b₂ hw.b₂ hj.b₂,
    hh hz.c₂ hw.c₂ hj.c₂,hh hz.d₂ hw.d₂ hj.d₂⟩

private theorem mix_bound {x y z X Y Z : Rows}
    (h : Shares θ v) (hε : 0 ≤ ε) (hx : Covers X x) (hy : Covers Y y)
    (hz : Covers (add Z (constant ε)) z) :
    Covers (add (Rows.blend θ v X Y Z) (constant ε)) (Rows.blend θ v x y z) := by
  have hs {i j k I J K : ℝ} (hi : i ≤ I) (hj : j ≤ J) (hk : k ≤ K + ε) :
      Phases.mix θ v i j k ≤ Phases.mix θ v I J K + ε := by
    refine (h.mono (hi.trans (le_add_of_nonneg_right hε))
      (hj.trans (le_add_of_nonneg_right hε)) hk).trans_eq ?_
    unfold Phases.mix
    ring
  exact ⟨hs hx.a₁ hy.a₁ hz.a₁,hs hx.b₁ hy.b₁ hz.b₁,
    hs hx.c₁ hy.c₁ hz.c₁,hs hx.d₁ hy.d₁ hz.d₁,
    hs hx.a₂ hy.a₂ hz.a₂,hs hx.b₂ hy.b₂ hz.b₂,
    hs hx.c₂ hy.c₂ hz.c₂,hs hx.d₂ hy.d₂ hz.d₂⟩

/-- Combine two scalar Gaussian phases and one further pair of channel
inputs. The latter pair can have any positive dimension. -/
private theorem combine {n : ℕ} (x y : Input n) (hn : 0 < n)
    (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1)
    (hP : 0 < P) (hQ : 0 < Q) (hr : 0 ≤ r) (h : Shares θ v)
    (hε : 0 ≤ ε) (hx : x.power ≤ (1+r)*P) (hy : y.power ≤ (1+r)*Q) {z : Rows}
    (hz : Covers (add (rows a b x y) (constant ε)) (add z (increase g P Q r))) :
    ∃ s ∈ laws a b n, Feasible s ((1+r)*P) ((1+r)*Q) ∧
      Covers (add (average s) (constant ε))
        (Rows.blend θ v (add (GaussianRows.base g P Q) (baseIncrease g P Q r))
          (add (GaussianRows.rev g P Q) (increase g P Q r)) (add z (increase g P Q r))) := by
  obtain ⟨s,hs,hps,hcs⟩ := reference ha hb hg hP hQ hr hn
  obtain ⟨t,ht,hpt,hct⟩ := reversed ha hb hg hg1 hP hQ hr hn
  have hm := single_mem a b x y hn le_rfl
  have hf := (single_feasible a b x y).mpr ⟨hx,hy⟩
  refine ⟨_,h.mem hs ht hm,h.feasible hps hpt hf,?_⟩
  rw [h.average_eq,single_average]
  exact mix_bound h hε hcs hct hz

private theorem power {n : ℕ} (x : Input n) (hn : 0 < n) (hP : 0 < P)
    (hr : 0 ≤ r) (hx : x.power ≤ P) :
    (x.boost (r*P)).power ≤ (1+r)*P := by
  refine (x.boost_power_le hn (mul_nonneg hr hP.le)).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add_left hx _

variable {u : Scheme.{0}} {z : Rows} {t : Rates}

private theorem mixed_rate {n : ℕ} (x y : Input n) (hn : 0 < n)
    (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1)
    (hQ : 1 ≤ Q) (hPQ : Q ≤ P) (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : Shares θ v)
    (hw : 1-g^2/8 ≤ 1-(1+v)*θ)
    (hx : x.power ≤ P) (hy : y.power ≤ Q) (hε : 0 ≤ ε)
    (hc : Covers (average u) z) (hz : Schedule.Close (rows a b x y) (average u) ε)
    (hxy : Covers (rows a b (x.boost (r*P)) (y.boost (r*Q)))
      (add (rows a b x y) (increase g P Q r)))
    (ht : (Rows.blend θ v (GaussianRows.base g P Q) (GaussianRows.rev g P Q) z).Allows t) :
    ∃ s ∈ laws a b n, Feasible s ((1+r)*P) ((1+r)*Q) ∧ ∃ q : Rates,
      (average s).Allows q ∧ t.sum + log (1 + g*(r*P)/(1+g*P))/2 ≤ q.sum + 2*ε := by
  have hq := zero_lt_one.trans_le hQ
  have hp := hq.trans_le hPQ
  obtain ⟨t',ht',he⟩ := transfer hg hg1.le hQ hPQ hr hr1 h hw ht
  obtain ⟨s,hs,hf,hs'⟩ := combine _ _ hn ha hb hg hg1 hp hq hr h hε
    (power x hn hp hr hx) (power y hn hq hr hy) (close_add hz hc hxy)
  obtain ⟨q,hq',hr'⟩ := trim hε (nonnegative hs) (Admission.transfer hs' ht')
  exact ⟨s,hs,hf,q,hq',he.trans hr'⟩

/-- At every prescribed accuracy there is a feasible split at the new
powers. Only the approximation of the last phase depends on the accuracy. -/
theorem approximate (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1)
    (hQ : 1 ≤ Q) (hPQ : Q ≤ P) (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : Shares θ v)
    (hw : 1-g^2/8 ≤ 1-(1+v)*θ)
    (hu : u ∈ laws a b d) (hp : Feasible u P Q) (hc : Covers (average u) z)
    (ht : (Rows.blend θ v (GaussianRows.base g P Q) (GaussianRows.rev g P Q) z).Allows t)
    (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ s ∈ laws a b n, Feasible s ((1+r)*P) ((1+r)*Q) ∧ ∃ q : Rates,
      (average s).Allows q ∧ t.sum + log (1 + g*(r*P)/(1+g*P))/2 ≤ q.sum + ε := by
  have hq := zero_lt_one.trans_le hQ
  have hP := hq.trans_le hPQ
  obtain ⟨n,hn,x,y,_,_,hx,hy,hz⟩ := Schedule.single hu hp hP hq (half_pos hε)
  have hxy := boost_rows x y hn ha hb hx.le hy.le (mul_nonneg hr hP.le) (mul_nonneg hr hq.le)
  obtain ⟨s,hs,hf,q,hq',hr'⟩ := mixed_rate x y hn ha hb hg hg1 hQ hPQ hr hr1 h hw
    hx.le hy.le (half_pos hε).le hc hz hxy ht
  exact ⟨n,hn,s,hs,hf,q,hq',by linarith only [hr']⟩

/-- Increase both power budgets by a factor between one and two. The
third phase may have any public distribution satisfying the old budgets.
Taking the supremum over lengths removes its approximation error. -/
theorem scheme (ha : a^2 = g) (hb : b^2 = g) (hg : 0 < g) (hg1 : g < 1)
    (hQ : 1 ≤ Q) (hPQ : Q ≤ P) (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : Shares θ v)
    (hw : 1-g^2/8 ≤ 1-(1+v)*θ)
    (hu : u ∈ laws a b d) (hp : Feasible u P Q) (hc : Covers (average u) z)
    (ht : (Rows.blend θ v (GaussianRows.base g P Q) (GaussianRows.rev g P Q) z).Allows t) :
    t.sum + log (1 + g*(r*P)/(1+g*P))/2 ≤ Operational.sumCapacity a b ((1+r)*P) ((1+r)*Q) := by
  have hq := zero_lt_one.trans_le hQ
  have hP := hq.trans_le hPQ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_,_,_,hs,hf,_,hq',he⟩ := approximate ha hb hg hg1 hQ hPQ hr hr1 h hw hu hp hc ht hε
  exact he.trans (add_le_add_left (capacity_of_scheme hs hf (by positivity) (by positivity) hq') ε)

end Letters.Boost
