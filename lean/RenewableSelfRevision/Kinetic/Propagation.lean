import RenewableSelfRevision.Kinetic.Evolution

noncomputable section
namespace RenewableSelfRevision.Kinetic
open Predictor Set Real Finset Filter MeasureTheory intervalIntegral
open scoped Classical Matrix Matrix.Norms.Operator NNReal Topology

variable {S : Type*} [Fintype S] {a b c t : ℝ} {Q : ℝ → Mat S}

def entry (i j : S) := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

theorem entry_integrable {f : ℝ → Mat S} (hf : IntervalIntegrable f volume a b) (i j : S) :
    IntervalIntegrable (fun x => f x i j) volume a b :=
  ⟨(entry i j).integrable_comp hf.1,(entry i j).integrable_comp hf.2⟩

theorem at_entry {f : ℝ → Mat S} (hf : IntervalIntegrable f volume a b) (i j : S) :
    (∫ x in a..b, f x) i j = ∫ x in a..b, f x i j :=
  ((entry i j).intervalIntegral_comp_comm hf).symm

variable (d : Bool) (hab : a ≤ b) (h : Bounded Q c)

theorem propagate {f : Path S a b} (hf : ∀ t, Stochastic (f t)) (x : Icc a b) :
    Stochastic (sweep d hab h f x) := by
  let ψ := density d a b c Q (extend hab f)
  have he (u) : Stochastic (mix d (extend hab f u) (Step (Q u) c)) :=
    mix_stochastic _ (hf (projIcc _ _ hab u)) (h.uniform u)
  have hr (u) (i : S) : ∑ j, ψ u i j = stepSize d a b c u := by
    simp only [ψ,density,Matrix.smul_apply,smul_eq_mul,←mul_sum,(he u).rows,mul_one]
  have hi : IntervalIntegrable ψ volume (start d a x.val) (stop d b x.val) :=
    density_integrable d _ _ h (extend hab f).continuous _ _
  have hp := scale_pos d a b c x.val
  rw [sweep_apply]
  change Stochastic ((scale d a b c x.val)⁻¹ • (1 + ∫ u in start d a x.val..stop d b x.val, ψ u))
  constructor
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,at_entry hi]
    refine mul_nonneg (inv_nonneg.mpr hp.le) (add_nonneg (Stochastic.id.nn i j)
      (intervalIntegral.integral_nonneg (ordered d x.property) (fun u _ => ?_)))
    exact mul_nonneg (mul_nonneg h.pos.le (scale_pos _ _ _ _ _).le) ((he u).nn i j)
  intro i
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,←mul_sum,sum_add_distrib,
    Stochastic.id.rows,at_entry hi]
  rw [←intervalIntegral.integral_finset_sum (fun j _ => entry_integrable hi i j)]
  simp_rw [hr]
  rw [mass,add_sub_cancel,inv_mul_cancel₀ hp.ne']

theorem probability (t : ℝ) : Stochastic (solution d hab h t) := by
  let I : Path S a b := ContinuousMap.const (Icc a b) 1
  let r := sweep d hab h
  have he (n : ℕ) (u) : Stochastic ((r^[n] I) u) := by
    induction n generalizing u with
    | zero => exact Stochastic.id
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact propagate d hab h ih _
  have hm := ContractingWith.tendsto_iterate_fixedPoint (contracting d hab h) I
  let u := projIcc a b hab t
  have hc : Continuous (fun f : Path S a b => f u) := by fun_prop
  exact Stochastic.closed (hc.continuousAt.tendsto.comp hm) (fun n => he n u)

theorem norm (t : ℝ) : ‖solution d hab h t‖ ≤ 1 := (probability d hab h t).subkernel.norm

theorem left : solution true hab h a = 1 := by
  have he := equation true hab h (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  simpa [start,stop,scale,span] using he

theorem right : solution false hab h b = 1 := by
  have he := equation false hab h (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  simpa [start,stop,scale,span] using he

end RenewableSelfRevision.Kinetic
