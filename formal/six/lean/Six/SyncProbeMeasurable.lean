import Six.SyncJoinObserved
import Six.SyncProjectAlgebra

/-! The heated posterior and the score test are measurable along the
entire clock interval. Work on the subtype first, so that no value of
a clock before its start is needed. -/

noncomputable section
namespace Six.SyncProbe

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Entropy
  Letters.InformationDerivative SyncProject Real Sync Finset
open scoped Classical

variable {ι Ω : Type} [MeasurableSpace Ω] {n : ℕ}

theorem vector_meas {X : Ω → Space n} (h : ∀ i, Measurable (fun z => X z i)) :
    Measurable X :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
    (show Measurable (fun z i => X z i) from measurable_pi_iff.mpr h)

theorem proj_meas {X : Ω → Space n} (h : Measurable X) (i : Fin n) :
    Measurable (fun z => X z i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).continuous.measurable.comp h

theorem norm_input_meas (X : Word n) {K : Ω → Fin n → ℝ}
    (hk : ∀ i, Measurable (fun z => K z i)) (j : X.I) :
    Measurable (fun z => normalized X (K z) j) := by
  refine vector_meas fun i => ?_
  change Measurable (fun z => exp (-log (K z i)/2) * X.X j i)
  exact ((hk i).log.neg.div_const _).exp.mul measurable_const

variable {U V : Ω → ι → Space n} {K : Ω → Fin n → ℝ} {Y : Ω → Space n}
    {h t : Ω → ℝ} (β : ℝ) (i : Fin n)

theorem star_meas (hu : ∀ j, Measurable (fun z => U z j))
    (hk : ∀ l, Measurable (fun z => K z l)) (j : ι) :
    Measurable (fun z => SyncProject.star (U z) (K z) β j) := by
  refine vector_meas fun l => ?_
  simp only [SyncProject.star_apply,SyncProject.a,SyncProject.T]
  exact ((measurable_const.add (measurable_const.div (hk l))).sqrt.inv).mul
    (proj_meas (hu j) l)

variable [Fintype ι] (p : Law ι)

theorem estimate_meas (f : Ω → ι → ℝ) (hu : ∀ j, Measurable (fun z => U z j))
    (hy : Measurable Y) (hf : ∀ j, Measurable (fun z => f z j)) :
    Measurable (fun z => MMSE.estimate p (U z) (f z) (Y z)) := by
  have ha (j) : Measurable (fun z => atom p (U z) j (Y z)) := by
    unfold atom Score.component
    exact measurable_const.mul (measurable_const.mul
      ((hy.sub (hu j)).norm.pow_const (2:ℕ))).exp
  have hd : Measurable (fun z => pdf p (U z) (Y z)) :=
    Finset.measurable_fun_sum univ fun j _ => ha j
  exact Finset.measurable_fun_sum univ fun j _ => ((ha j).div hd).mul (hf j)

theorem projection_meas (hu : ∀ j, Measurable (fun z => U z j))
    (hv : ∀ j, Measurable (fun z => V z j)) (hk : ∀ l, Measurable (fun z => K z l))
    (hh : Measurable h) (ht : Measurable t) (hy : Measurable Y) :
    Measurable (fun z => SyncProject.Q p (U z) (V z) (K z) β i (h z) (t z) (Y z)) ∧
    Measurable (fun z => (t z-h z) *
      SyncProject.posterior p (U z) (V z) (K z) β i (Y z)) := by
  have hs := star_meas β hu hk
  have hu' := estimate_meas p (fun z j => U z j i) hs hy (fun j => proj_meas (hu j) i)
  have hv' := estimate_meas p (fun z j => V z j i) hs hy (fun j => proj_meas (hv j) i)
  have hy' := proj_meas hy i
  have ha : Measurable (fun z => SyncProject.a (K z) β i) :=
    (measurable_const.add (measurable_const.div (hk i))).sqrt.inv
  have hv₀ := (ht.sub hh).mul hv'
  have hc : Measurable (fun z => SyncProject.score p (U z) (K z) β i (Y z)) := by
    simp_rw [SyncProject.score_eq]
    exact (hy'.sub (ha.mul hu')).div ((hk i).add measurable_const).sqrt
  have hy₀ : Measurable (fun z => actual (K z) β i (Y z)) :=
    ((hk i).add measurable_const).sqrt.mul hy'
  exact ⟨(((measurable_const.add hh).mul (hk i).sqrt).mul hc).sub
    (((hh.mul (hy₀.sub (measurable_const.mul hc))).div (hk i).sqrt)) |>.sub hv₀,hv₀⟩

end Six.SyncProbe

namespace Six.SyncJoin.Setup
open MeasureTheory ProbabilityTheory Letters Letters.Channel Real Sync SyncProbe Finset Set

variable {n m : ℕ} (s : Setup n m) (lam : ℝ) (X Z : Word (n+m))
    (β : ℝ) (S : Finset (Fin (n+m)))

theorem clocks_meas (i : Fin (n+m)) :
    Measurable (fun z : s.span => s.directHeat lam z i) ∧
    Measurable (fun z : s.span => s.oppositeHeat lam z i) ∧
    Measurable (fun z : s.span => s.firstScale lam z i) ∧
    Measurable (fun z : s.span => s.priceRate lam z i) := by
  let c := full s.hd s.hdq lam s.L i
  have hm (f : ℝ → ℝ) (hc : ∀ v, ContinuousOn f (Icc (log (s.d/s.q)) v)) :
      Measurable (fun z : s.span => f z) := by
    refine Continuous.measurable (continuous_iff_continuousAt.mpr fun z => ?_)
    exact ((hc (z+1)).continuousAt (Icc_mem_nhds z.property (lt_add_one _))).comp
      continuous_subtype_val.continuousAt
  refine ⟨hm (s.run lam i).k ?_,hm (s.run lam i).s ?_,hm (s.run lam i).h ?_,
    hm (s.run lam i).rate ?_⟩
  · intro v
    rw [run,FullClock.same_k,← c.same_k v]
    exact (c.finite v).k_cont
  · intro v
    rw [run,FullClock.same_s,← c.same_s v]
    exact (c.finite v).s_cont
  · intro v
    rw [run,FullClock.same_h,← c.same_h v]
    exact (c.finite v).h_cont
  · intro v
    rw [run,FullClock.same_rate,← c.same_rate v]
    exact (c.finite v).rate_cont

local notation "γ" => stdGaussian (Space (n+m))
local notation "p" => ShiftLaw.mix X.p Z.p

theorem tests_meas (i : Fin (n+m)) (j : X.I × Z.I) :
    Measurable (fun z : s.span × Space (n+m) =>
      s.testQ lam X Z β z.1 i (s.standardized lam X Z β z.1 j + z.2)) ∧
    Measurable (fun z : s.span × Space (n+m) =>
      s.testD lam X Z β z.1 i (s.standardized lam X Z β z.1 j + z.2)) := by
  let Ω := s.span × Space (n+m)
  have hk (l) : Measurable (fun z : Ω => s.directHeat lam z.1 l) :=
    (s.clocks_meas lam l).1.comp measurable_fst
  have ht (l) : Measurable (fun z : Ω => s.oppositeHeat lam z.1 l) :=
    (s.clocks_meas lam l).2.1.comp measurable_fst
  have hh : Measurable (fun z : Ω => s.firstScale lam z.1 i) :=
    (s.clocks_meas lam i).2.2.1.comp measurable_fst
  have hv (l) : Measurable (fun z : Ω => s.secondInput lam X Z z.1 l) :=
    norm_input_meas Z (K := fun z : Ω => s.oppositeHeat lam z.1) ht l.2
  have hu (l) : Measurable (fun z : Ω => s.pairInput lam X Z z.1 l) :=
    (norm_input_meas X (K := fun z : Ω => s.directHeat lam z.1) hk l.1).add (hv l)
  have hy : Measurable (fun z : Ω => s.standardized lam X Z β z.1 j + z.2) :=
    (star_meas β (U := fun z : Ω => s.pairInput lam X Z z.1)
      (K := fun z : Ω => s.directHeat lam z.1) hu hk j).add measurable_snd
  exact projection_meas β i p (U := fun z : Ω => s.pairInput lam X Z z.1)
    (V := fun z : Ω => s.secondInput lam X Z z.1)
    (K := fun z : Ω => s.directHeat lam z.1) hu hv hk hh (ht i) hy

theorem atCost_meas (f : ℝ → Fin (n+m) → Space (n+m) → ℝ)
    (hf : ∀ i j, Measurable (fun z : s.span × Space (n+m) =>
      f z.1 i (s.standardized lam X Z β z.1 j + z.2))) :
    AEStronglyMeasurable (fun w => s.atCost lam X Z β S w (f w)) (volume.restrict s.span) := by
  refine AEMeasurable.aestronglyMeasurable
    (aemeasurable_restrict_of_measurable_subtype (show MeasurableSet s.span from measurableSet_Ioi) ?_)
  refine Finset.measurable_fun_sum S fun i _ =>
    (s.clocks_meas lam i).2.2.2.mul (Finset.measurable_fun_sum univ fun j _ => ?_)
  exact measurable_const.mul
    (((hf i j).pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right' (ν := γ)).measurable

theorem projectedCost_meas (_hβ : 0 < β) :
    AEStronglyMeasurable (s.projectedCost lam X Z β S) (volume.restrict s.span) :=
  s.atCost_meas lam X Z β S (s.testQ lam X Z β) (fun i j => (s.tests_meas lam X Z β i j).1)

theorem predictionCost_meas (_hβ : 0 < β) :
    AEStronglyMeasurable (s.predictionCost lam X Z β S) (volume.restrict s.span) :=
  s.atCost_meas lam X Z β S (s.testD lam X Z β) (fun i j => (s.tests_meas lam X Z β i j).2)

end Six.SyncJoin.Setup
