import Six.SyncJoinMarginal
import Six.SplitInfo

/-! Extra noise contracts information about a finite disclosure of
the high input. The reference divergence is the same one used in
the high loss at variance 1.6. -/

noncomputable section
namespace Six.SyncProbe

open Letters Letters.Channel Letters.Entropy Letters.InformationDerivative
  MeasureTheory ProbabilityTheory Label Real Finset
open scoped RealInnerProductSpace Classical

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n m : ℕ}

open SyncJoin HeatBlocks FineDiagonal

variable {p : Law ι} (l : Split p α) (W : ι → Space m) (t : ℝ)

theorem split_sum (f : ι → ℝ) :
    (∑ a, l.weight.prob a * ∑ i, (l.post a).prob i * f i) =
      ∑ i, p.prob i * f i := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,l.mix]

def refAxis (q : Law ι) (i : Fin m) :=
  log (1+t) + (HeatBlocks.energy (axes m) q W i + t)/(1+t) - 1

theorem ref_avg (i : Fin m) :
    (∑ a, l.weight.prob a * refAxis W t (l.post a) i) = refAxis W t p i := by
  have he : (∑ a, l.weight.prob a * HeatBlocks.energy (axes m) (l.post a) W i) =
      HeatBlocks.energy (axes m) p W i :=
    split_sum l (fun j => ⟪axes m i,W j⟫^2)
  unfold refAxis
  simp only [mul_sub,mul_add,← mul_div_assoc,sum_sub_distrib,sum_add_distrib,← sum_div,
    ← sum_mul,l.weight.total,one_mul,he]

def Dhigh (q : Law ι) :=
  D (axes m) q W (fun _ => 1) (fun _ => t)

def highCenters := centers (axes m) W (fun _ => t)

theorem Dhigh_eq (q : Law ι) :
    Dhigh W t q = (∑ i, refAxis W t q i) -
      2 * gaussian (highCenters W t) q.prob -
      ((∑ _ : Fin m, log t) - (Module.finrank ℝ (Space m) : ℝ) * (1+log (2*π))) := by
  rw [gaussian_eq]
  unfold Dhigh highCenters HeatBlocks.D HeatBlocks.H refAxis
  ring

theorem Dhigh_avg :
    (∑ a, l.weight.prob a * Dhigh W t (l.post a)) =
      Dhigh W t p + l.outputInfo (highCenters W t) := by
  have he : (∑ a, l.weight.prob a * ∑ i, refAxis W t (l.post a) i) =
      ∑ i, refAxis W t p i := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [ref_avg]
  have hc : (∑ a, l.weight.prob a * (2 * gaussian (highCenters W t) (l.post a).prob)) =
      2 * ∑ a, l.weight.prob a * gaussian (highCenters W t) (l.post a).prob := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [Dhigh_eq]
  generalize ((∑ _ : Fin m, log t) - (Module.finrank ℝ (Space m) : ℝ) * (1+log (2*π))) = B
  simp only [mul_sub,sum_sub_distrib]
  rw [he,hc,← sum_mul,l.weight.total,one_mul,Split.outputInfo]
  ring

theorem Dhigh_nn (q : Law ι) (ht : 0 < t) : 0 ≤ Dhigh W t q :=
  D_nonneg _ _ _ _ _ (fun _ => ht) (fun _ => add_pos one_pos ht)

theorem Dhigh_contract (q : Law ι) (ht : 1.6 ≤ t) :
    (1+t) * Dhigh W t q ≤ 3 * Dhigh W 1.6 q := by
  have h := contraction (axes m) q W (fun _ => 1) (fun _ => 1.6)
    (fun _ => by norm_num) (fun _ => by norm_num) (c := 2.6) (fun _ => by norm_num)
    (sub_nonneg.mpr ht)
  rw [show (2.6:ℝ)+(t-1.6)=1+t by ring, show (1.6:ℝ)+(t-1.6)=t by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Dhigh_nn W 1.6 q (by norm_num)))

theorem high_info (ht : 1.6 ≤ t) :
    l.outputInfo (highCenters W t) ≤ 3/(1+t) * (Dhigh W 1.6 p + l.inputInfo) := by
  have hu : 0 < t := by linarith
  have hn := Dhigh_nn W t p hu
  have h := sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left
    (Dhigh_contract W t (l.post a) ht) (l.weight.nonneg a))
  simp_rw [mul_left_comm (l.weight.prob _) (1+t),mul_left_comm (l.weight.prob _) (3:ℝ),
    ← mul_sum,Dhigh_avg] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos one_pos hu)]
  linarith only [h,mul_nonneg (add_pos one_pos hu).le hn,
    l.outputInfo_le_inputInfo (highCenters W 1.6)]


/-- The extra observation has variance r and the receiver has
additional heat r². The same threshold works for every input law. -/
theorem price {K C δ r E W P : ℝ} (hK : 0 ≤ K) (hC : 0 < C) (hr : 1 ≤ r)
    (hs : K + 7*C ≤ δ*r) (hE : 0 ≤ E) (hW : 0 ≤ W)
    (h : P/r ≤ K/r^2*E + ((C/r^2*E + 3*C/r^2*W) + 3*C/r^2*(E/r))) :
    P ≤ δ*(E+W) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have h₀ : 0 ≤ 3*C/r^2 := by positivity
  have hu := mul_le_mul_of_nonneg_left (div_le_self hE hr) h₀
  have ha := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hp).mpr hs : (K+7*C)/r ≤ δ) (add_nonneg hE hW)
  refine le_trans ?_ ha
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  have h₁ := (div_le_iff₀ hp).mp h
  have h₂ : P*r ≤ K*E + C*E + 3*C*W + 3*C*E := by
    refine le_trans ?_ (le_of_eq (show
        (K/r^2*E + ((C/r^2*E + 3*C/r^2*W) + 3*C/r^2*E))*r*r =
        K*E + C*E + 3*C*W + 3*C*E by field_simp; ring))
    exact mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (add_le_add le_rfl hu)) hp.le)) hp.le
  linarith only [h₂,mul_nonneg hK hW,mul_nonneg hC.le hE,mul_nonneg hC.le hW]

end Six.SyncProbe
