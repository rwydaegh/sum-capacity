import Letters.ListIndex
import Letters.Signals
import Letters.MarkedRows

/-! The second receiver can decode the chosen index from the output
and list alone. Its information equals the Gaussian increment less
the exact cost of revealing the list. -/
noncomputable section

namespace Letters.ListIndex
open MeasureTheory ProbabilityTheory InformationTheory GaussianList Real
open scoped ENNReal

variable {ι E : Type*} [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι]
    [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def residual (l : ℝ) (z : Data ι E) := z.1.2 - l • z.1.1 z.2

theorem residual_law (l : ℝ) :
    HasLaw (residual l) (gaussian E 1) (full ι E l) := by
  have he : Measurable (fun z : (ι → E) × ι => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hm : Measurable (residual (ι := ι) (E := E) l) :=
    measurable_fst.snd.sub ((he.comp (measurable_fst.fst.prodMk measurable_snd)).const_smul _)
  refine ⟨hm.aemeasurable,?_⟩
  have hh : residual l ∘ keep (ι := ι) (E := E) l = fun z => z.2.2 := by
    funext z
    simp [keep, residual, observe]
  rw [full,Measure.map_map hm (measurable_keep l),hh,gaussian_one]
  exact (measurePreserving_snd.comp measurePreserving_snd).map_eq

theorem output_law (l : ℝ) :
    HasLaw (fun z : Data ι E => z.1.2) (gaussian E (1+l^2)) (full ι E l) := by
  let : IsProbabilityMeasure (gaussian E 1) := gaussian_probability one_pos
  let : IsProbabilityMeasure (gaussian E (1+l^2)) := gaussian_probability (by positivity)
  refine ⟨measurable_fst.snd.aemeasurable,?_⟩
  change (full ι E l).map (Prod.snd ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_snd measurable_fst]
  change (full ι E l).fst.snd = _
  rw [marginal l (Classical.arbitrary ι), Empirical.Ensemble.joint_snd]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] [Nonempty ι] in
theorem log_density (l : ℝ) (z : Data ι E) :
    log (density l z) = (Module.finrank ℝ E : ℝ) / 2 * log (1+l^2) +
      ‖z.1.2‖^2 / (2*(1+l^2)) - ‖residual l z‖^2 / 2 := by
  have hu : 0 < 1+l^2 := by positivity
  have hp (u : ℝ) (hu' : 0 < u) (y : E) :
      log (GaussianList.pdf u y) = -‖y‖^2/(2*u) - (Module.finrank ℝ E : ℝ)/2 * log (2*Real.pi*u) := by
    rw [GaussianList.pdf, log_div (exp_pos _).ne' (show mass E u ≠ 0 by unfold mass; positivity),
      log_exp, mass, log_rpow (by positivity)]
  rw [density,ratio,log_div (pdf_pos one_pos _).ne' (pdf_pos hu _).ne',hp 1 one_pos,
    hp _ hu,mul_one (2*Real.pi),log_mul (show 2*Real.pi ≠ 0 by positivity) hu.ne']
  unfold residual
  ring

theorem density_llr (l : ℝ) :
    llr (full ι E l) ((base ι E l).prod (Fano.uniform ι)) =ᵐ[full ι E l]
      fun z => log (density l z) := by
  let ν := (base ι E l).prod (Fano.uniform ι)
  have hac : full ι E l ≪ ν := by rw [density_eq]; exact withDensity_absolutelyContinuous _ _
  apply hac.ae_le
  filter_upwards [Measure.rnDeriv_withDensity ν (measurable_density l).ennreal_ofReal] with z hz
  change log (((full ι E l).rnDeriv ν z).toReal) = _
  rw [density_eq, Empirical.output,hz, density, ENNReal.toReal_ofReal (ratio_pos _ _ _).le]

theorem total (l : ℝ) (hn : 0 < Module.finrank ℝ E) :
    let d := klDiv (full ι E l) ((base ι E l).prod (Fano.uniform ι))
    d ≠ ∞ ∧ d.toReal = (Module.finrank ℝ E : ℝ) / 2 * log (1+l^2) := by
  have hn' : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hu : 0 < 1+l^2 := by positivity
  have hx := Signals.power hu (output_law (ι := ι) (E := E) l)
  have hy := Signals.power one_pos (residual_law (ι := ι) (E := E) l)
  have hix : Integrable (fun z : Data ι E => ‖z.1.2‖^2) (full ι E l) := by
    by_contra h
    rw [integral_undef h] at hx
    exact (mul_pos hu hn').ne' hx.symm
  have hiy : Integrable (fun z => ‖residual l z‖^2) (full ι E l) := by
    by_contra h
    rw [integral_undef h] at hy
    exact (mul_pos one_pos hn').ne' hy.symm
  let c := (Module.finrank ℝ E : ℝ) / 2 * log (1+l^2)
  have hac : full ι E l ≪ (base ι E l).prod (Fano.uniform ι) := by
    rw [density_eq]
    exact withDensity_absolutelyContinuous _ _
  have hsum : Integrable (fun z : Data ι E => c + ‖z.1.2‖^2 / (2*(1+l^2))) (full ι E l) :=
    (integrable_const c).add (hix.div_const _)
  constructor
  · apply klDiv_ne_top hac
    refine (hsum.sub (hiy.div_const 2)).congr ?_
    filter_upwards [density_llr (ι := ι) (E := E) l] with z hz
    rw [hz, log_density]
    rfl
  · rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae (density_llr l)]
    simp_rw [log_density]
    rw [integral_sub hsum (hiy.div_const 2),
      integral_add (integrable_const c) (hix.div_const _),
      integral_div, integral_div, hx, hy, integral_const, probReal_univ, one_smul]
    unfold c
    field_simp
    ring

/-- Revealing the list removes exactly its own information from the
available index information. -/
theorem index_balance (l : ℝ) (k : ι) (hn : 0 < Module.finrank ℝ E) :
    (iid E l k).information.toReal + (info (full ι E l) (Fano.uniform ι)).toReal =
      (Module.finrank ℝ E : ℝ) / 2 * log (1+l^2) := by
  obtain ⟨hf,hh⟩ := total (ι := ι) l hn
  rw [decompose l k] at hf hh
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hf).1 (ENNReal.add_ne_top.mp hf).2] at hh
  exact hh

open IndexRate Comparison Separation MarkedRows MarkedPhase Sharp

/-- At the powers of the marked phase, the conservative b₂ row is
precisely the information about the index in the list and output. -/
theorem second_row {g : ℝ} (hg : 0 < g) (k n : ℕ) (hn : 0 < n) :
    (row g k n).b₂ = 2 * (info
      (full (Index k n) (Space n) (ListLoss.second g k n))
      (Fano.uniform (Index k n))).toReal / n := by
  let : Nonempty (Index k n) := ⟨⟨0,pow_pos hn (k-1)⟩⟩
  let j : Index k n := ⟨0,pow_pos hn (k-1)⟩
  let l := ListLoss.second g k n
  have hp : 0 < P k n := by unfold P; positivity
  have hq : 0 < Q k n := by unfold Q; positivity
  have h₀ : (n : ℝ) ≠ 0 := by positivity
  have he : log (1+l^2) = log (B₂ g (P k n) (Q k n)) - log (1+g*P k n) := by
    rw [← log_div (by unfold B₂; positivity) (by positivity)]
    congr 1
    unfold B₂ l ListLoss.second
    rw [sq_sqrt (by positivity)]
    field_simp
  have hi := index_balance (E := Space n) l j (by simpa [Space] using hn)
  rw [he] at hi
  simp only [Space, finrank_euclideanSpace_fin] at hi
  simp only [row,e₂,ListLoss.cost,dite_eq_left hn]
  dsimp only [j,l,Space,Index] at hi ⊢
  field_simp
  linarith

end Letters.ListIndex
