import Six.EntranceRealHeat
import Six.EntranceRealSquare

/-! Correct the conditional entropies along the actual two-block
amplitude path, keeping the marginal divergence of the side reading
inside both entropy functions. -/

noncomputable section
namespace Six.EntranceReal

open Set Real Comparison Comparison.TwoRows
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : Constants) (v : Reference) (f : Frame) (i j : Row) (b : Heats)
    (m : Smoothing k b) {δ u : ℝ} (hv : Valid v δ) (hg : 5*v.g ≤ b.η₀)

def amp (u : ℝ) (l : Bool) := EulerPath.beta (speed k v b l) u

def correction (z : Bool → ℝ) (u : ℝ) (l : Bool) :=
  length f j l * log (base v l * amp k v b u l) +
    z l/(base v l * amp k v b u l) + amp k v b u l * signalExcess v j l / base v l

def correctionRate (z : Bool → ℝ) (u : ℝ) (l : Bool) :=
  speed k v b l * (length f j l / amp k v b u l -
    z l/(base v l * amp k v b u l ^ 2) + signalExcess v j l / base v l)

def corrected (z : Bool → ℝ) (ψ : ℝ → ℝ) (u : ℝ) :=
  ψ u - ∑ l, correction k v f j b z u l

def velocity (s : Bool → Scores H) (u : ℝ) (l : Bool) :=
  -rate k v b u l * ‖(s l).S‖^2 + 2 * speed k v b l * ⟪(s l).S,(s l).Q⟫

def adjusted (z : Bool → ℝ) (s : Bool → Scores H) (u : ℝ) (l : Bool) :=
  (s l).slope (speed k v b l) (base v l) (target k v b u l) (amp k v b u l) -
    correctionRate k v f j b z u l

include hv hg m in
theorem amp_pos (hu : u ∈ Icc b.ell 1) (l : Bool) : 0 < amp k v b u l :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 7/8)
    (EulerPath.beta_bounds (speeds k v b hv hg l).1 (speeds k v b hv hg l).2 m.width hu).1

include hv hg m in
theorem target_pos (hu : u ∈ Icc b.ell 1) (l : Bool) : 0 < target k v b u l := by
  rw [← target_eq]
  exact add_pos_of_nonneg_of_pos (offset_bounds v hv l).1 (variance_pos k v b m hv hg hu l)

include hv hg m in
theorem velocity_eq (s : Bool → Scores H) (hu : u ∈ Icc b.ell 1) (l : Bool) :
    velocity k v b s u l =
      (s l).slope (speed k v b l) (base v l) (target k v b u l) (amp k v b u l) := by
  have hp := amp_pos k v b m hv hg hu l
  have he : -rate k v b u l =
      speed k v b l * (2*target k v b u l/amp k v b u l-base v l) := by
    unfold rate target EulerPath.speed EulerPath.T
    unfold amp at hp ⊢
    field_simp
    ring
  rw [velocity,he,Scores.slope]
  ring

include hv hg m in
theorem correction_derivative (z : Bool → ℝ) (hu : u ∈ Icc b.ell 1) (l : Bool) :
    HasDerivAt (fun t => correction k v f j b z t l) (correctionRate k v f j b z u l) u := by
  have ha := amp_pos k v b m hv hg hu l
  have hb := (amplitudes k v b hv l).1
  have hd : HasDerivAt (fun t => amp k v b t l) (speed k v b l) u := by
    refine ((((hasDerivAt_id' u).const_sub 1).const_mul (speed k v b l)).const_sub 1).congr_deriv ?_
    ring
  have h := hd.const_mul (base v l)
  have hp := (mul_pos hb ha).ne'
  refine ((((h.log hp).const_mul (length f j l)).add ((hasDerivAt_const u (z l)).fun_div h hp)).add
    ((hd.mul_const (signalExcess v j l)).div_const (base v l))).congr_deriv ?_
  unfold correctionRate
  field_simp
  ring

include hv hg m in
theorem flow (z : Bool → ℝ) (ψ : ℝ → ℝ) (s : Bool → Scores H)
    (hu : u ∈ Icc b.ell 1) (hd : HasDerivAt ψ (∑ l, velocity k v b s u l) u) :
    HasDerivAt (corrected k v f j b z ψ) (∑ l, adjusted k v f j b z s u l) u := by
  have hh : HasDerivAt (fun t => ∑ l, correction k v f j b z t l)
      (∑ l, correctionRate k v f j b z u l) u :=
    HasDerivAt.fun_sum fun l _ => correction_derivative k v f j b m hv hg z hu l
  refine (hd.sub hh).congr_deriv ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [adjusted,velocity_eq k v b m hv hg s hu l]

theorem correction_one (l : Bool) :
    correction k v f j b (noiseExcess v i j) 1 l = initialCorrection v f i j l := by
  simp only [correction,amp,EulerPath.beta,sub_self,mul_zero,sub_zero,mul_one,one_mul,
    initialCorrection,add_div]
  ring

theorem correction_ell (l : Bool) :
    correction k v f j b 0 b.ell l = terminalCorrection k v f j b l := by
  simp only [correction,amp,terminalCorrection,amplitude,Pi.zero_apply,zero_div,add_zero]

theorem ends (o : Observation) (ψ ψstar : ℝ → ℝ)
    (hs : i.Y ≤ kept v f i j + ψ 1)
    (ht : o.ψ₀ = ψstar b.ell + entropyShift k v f j b false + entropyShift k v f j b true)
    (he : o.highEnergy = terminalEnergy k v f j b false + terminalEnergy k v f j b true) :
    Endpoints k v f i j b o (corrected k v f j b (noiseExcess v i j) ψ)
      (corrected k v f j b 0 ψstar) := by
  refine ⟨⟨ψ 1,hs,?_⟩,⟨ψstar b.ell,?_,ht⟩,he⟩
  · simp only [corrected,Fintype.sum_bool,correction_one]
    ring
  · simp only [corrected,Fintype.sum_bool,correction_ell]
    ring

end Six.EntranceReal
