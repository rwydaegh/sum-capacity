import Six.MeanDegradeWord

/-! Exact energy at the end of the change of amplitude. The class
mean contributes shared power less its conditional squared error. -/

noncomputable section
namespace Six.MeanDegrade

open MeasureTheory ProbabilityTheory InformationTheory Letters Letters.Channel
  GaussianInputs Real AngleGeometry AngleBridge AngleTerminal Comparison FrameCov
  Comparison.TwoRows
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {ι : Type} [Fintype ι] {x : Word n}
    (e : Experiment x ι) (k : Constants) (v : Reference) (a : ι → Space n)
    (b : Heats) {δ : ℝ} (hv : Valid v δ)

include hv in
theorem original_energy :
    energy (original e k v a) =
      ((∑ i, axisPower x (a i)) + k.θ * Fintype.card ι)/(PhasePrice.P0 v.g v.s+k.θ) +
      (v.g/(v.z-v.g^2*v.r)) * ((∑ i, axisPower x (e.shared i)) - error e) := by
  have hp : 0 < PhasePrice.P0 v.g v.s+k.θ :=
    pos_of_mul_pos_right (one_pos.trans_le (references k v hv false).1) hv.hg.le
  have hM : 0 < v.z-v.g^2*v.r := one_pos.trans_le (references k v hv true).1
  have hm : MemLp e.mean 2 e.law := (shared_lp e).condExp (by norm_num)
  have hy := (hm.const_smul (√(v.g / (v.z-v.g^2*v.r)))).norm.integrable_sq
  simp only [Pi.smul_apply] at hy
  rw [energy,original,integral_map (measurable_word e k v a).aemeasurable (by fun_prop)]
  simp only [word,norm_pack]
  rw [integral_add (high_energy x k v a e.msg e.noise e.msg_meas e.noise_meas e.joint) hy,
    pilot_energy e k v a hp]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt (div_pos hv.hg hM).le,
    integral_const_mul,shared_energy]

def entranceEnergy := energy (heat (original e k v a) (√(exp 1*b.ell)) b.d)

theorem normalized :
    energy (highWord (original e k v a) b) = entranceEnergy e k v a b / b.q := by
  rw [energy,highWord,integral_map (by fun_prop) (by fun_prop)]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,sq_sqrt b.q_pos.le,
    integral_const_mul, div_eq_inv_mul]
  rfl

theorem entrance_energy :
    entranceEnergy e k v a b = exp 1*b.ell * energy (original e k v a) +
      b.d * ((Fintype.card ι : ℝ) + e.dim) := by
  have h := (heat_energy (original_finite e k v a) (√(exp 1*b.ell)) (d_pos b).le).2
  rw [sq_sqrt (mul_pos (exp_pos _) b.ell_pos).le] at h
  refine h.trans ?_
  simp [Space,Fintype.card_sum]

variable (f : Frame) (j : Row)

include hv in
private theorem normalized_terminal (l : Bool) :
    terminalEnergy k v f j b l =
      exp 1*b.ell / interference k v l *
        (length f j l * interference k v l + signalExcess v j l) + length f j l * b.d := by
  have hb := (amplitudes k v b hv l).1
  have hM : 0 < interference k v l := one_pos.trans_le (references k v hv l).1
  rw [terminalEnergy, amplitude_eq]
  field_simp

include hv in
theorem energy_eq
    (hn : j.n = Fintype.card ι) (hd : f.nE = e.dim)
    (hp : j.mom.p = (∑ i, axisPower x (a i)) - j.n*PhasePrice.P0 v.g v.s)
    (hπ : j.mom.pi = v.g*(∑ i, axisPower x (e.shared i)) - f.nE*v.z)
    (he : j.mom.e = error e - f.nE*(v.g*v.r)) :
    entranceEnergy e k v a b = terminalEnergy k v f j b false + terminalEnergy k v f j b true := by
  have hg := hv.hg
  have hP : 0 < PhasePrice.P0 v.g v.s+k.θ :=
    pos_of_mul_pos_right (one_pos.trans_le (references k v hv false).1) hg.le
  have hM : 0 < v.z-v.g^2*v.r := one_pos.trans_le (references k v hv true).1
  rw [entrance_energy,original_energy e k v a hv,
    normalized_terminal k v b hv f j false, normalized_terminal k v b hv f j true]
  simp only [TwoRows.length, interference, signalExcess, Bool.false_eq_true, ite_false, ite_true,
    hp,hπ,he,hn,hd]
  field_simp
  ring

end Six.MeanDegrade
