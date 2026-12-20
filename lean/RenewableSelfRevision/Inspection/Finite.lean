import RenewableSelfRevision.Inspection.Initial
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)


namespace Frames

def fair : Measure Bool := (2:ℝ≥0∞)⁻¹ • Measure.dirac true +
  (2:ℝ≥0∞)⁻¹ • Measure.dirac false

instance : IsProbabilityMeasure fair := by
  refine ⟨?_⟩
  simp [fair,Measure.add_apply,Measure.smul_apply,ENNReal.inv_two_add_inv_two]

theorem half (b : Bool) : fair {b} = (2:ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fair,Measure.add_apply,Measure.smul_apply]

variable (B : Slot) (A : Set B.S)
abbrev Trials (k : ℕ) := B.S × (Fin k → Bool × d.Ω)

def experiment (k : ℕ) : Frames d (Trials d B k) where
  ν := B.prob.prod (Measure.pi (fun _ : Fin k => fair.prod d.μ))
  prob := inferInstance
  start := A ×ˢ univ
  first := (show MeasurableSet A from trivial).prod MeasurableSet.univ
  matched j t := if hj : j < k then (t.2 ⟨j,hj⟩).1 else false
  trial j t := if hj : j < k then (t.2 ⟨j,hj⟩).2 else Classical.choose (MeasureTheory.nonempty_of_measure_ne_zero (show d.μ univ ≠ 0 by simp))
  sensor j := by
    by_cases hj : j < k <;> simp only [hj,dite_true,dite_false] <;> fun_prop
  input j := by
    by_cases hj : j < k <;> simp only [hj,dite_true,dite_false] <;> fun_prop

theorem experiment_start (k : ℕ) :
    (experiment d B A k).ν.real (experiment d B A k).start = B.prob.real A := by
  change (B.prob.prod _).real (A ×ˢ univ) = _
  rw [measureReal_def,Measure.prod_prod,measure_univ,mul_one];rfl

def waiting (j : ℕ) {k : ℕ} (u : Fin k) : Set (Bool × d.Ω) :=
  if u.val < j then {false} ×ˢ d.refused else univ

theorem rectangle (k : ℕ) {j : ℕ} (hj : j ≤ k) :
    (experiment d B A k).queue j = A ×ˢ Set.pi univ (waiting d j) := by
  induction j with
  | zero => ext w;simp [queue,waiting,experiment,Set.mem_pi]
  | succ j ih =>
    rw [queue,ih (by omega)]
    have he : j < k := hj
    ext w
    simp only [mem_inter_iff,Set.mem_prod,Set.mem_pi,mem_univ,forall_const]
    refine ⟨fun h => ⟨h.1.1,fun u => ?_⟩,fun h => ⟨⟨h.1,fun u => ?_⟩,?_⟩⟩
    · by_cases hu : u.val = j
      · have hv : u = ⟨j,he⟩ := Fin.ext hu
        subst u
        simpa [frame,experiment,he,waiting] using h.2
      have hw : u.val < j + 1 ↔ u.val < j := by omega
      simpa [waiting,hw] using h.1.2 u
    · by_cases hu : u.val < j
      · simpa [waiting,hu,Nat.lt_succ_of_lt hu] using h.2 u
      simp [waiting,hu]
    simpa [waiting,frame,experiment,he] using h.2 ⟨j,he⟩

theorem matched_box (k j : ℕ) (hj : j < k) (s : Bool) (U : Set d.Ω) :
    (experiment d B A k).queue j ∩ (experiment d B A k).frame j s U =
    A ×ˢ Set.pi univ (Function.update (waiting d j) (⟨j,hj⟩ : Fin k) ({s} ×ˢ U)) := by
  rw [rectangle d B A k hj.le]
  ext w
  simp only [mem_inter_iff,Set.mem_prod,Set.mem_pi,mem_univ,forall_const]
  refine ⟨fun h => ⟨h.1.1,fun u => ?_⟩,fun h => ⟨⟨h.1,fun u => ?_⟩,?_⟩⟩
  · by_cases hu : u = ⟨j,hj⟩
    · subst u;simpa [frame,experiment,hj] using h.2
    simpa [hu] using h.1.2 u
  · by_cases hu : u = ⟨j,hj⟩
    · subst u;simp [waiting]
    simpa [hu] using h.2 u
  simpa [frame,experiment,hj] using h.2 ⟨j,hj⟩

theorem independent (k : ℕ) : (experiment d B A k).Fresh k := by
  intro j hj s U
  rw [matched_box d B A k j hj s U,rectangle d B A k hj.le]
  let K := fair.prod d.μ
  let v : Fin k := ⟨j,hj⟩
  have he (u : Fin k) :
      K (Function.update (waiting d j) v ({s} ×ˢ U) u) =
      K (waiting d j u) * (if u = v then (2:ℝ≥0∞)⁻¹ * d.μ U else 1) := by
    by_cases h : u = v
    · subst u
      rw [Function.update_self,if_pos rfl]
      have ht : waiting d j v = univ := by simp [v,waiting]
      rw [ht,measure_univ,one_mul,Measure.prod_prod,half]
    simp [h]
  change (B.prob.prod (Measure.pi (fun _ : Fin k => K))).real _ = _
  rw [measureReal_def,Measure.prod_prod,Measure.pi_pi]
  dsimp only [v] at he
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq']
  simp only [Finset.mem_univ,if_true]
  change _ = (B.prob.prod (Measure.pi (fun _ : Fin k => K))).real _ * d.μ.real U / 2
  rw [measureReal_def,Measure.prod_prod,Measure.pi_pi]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,measureReal_def]
  ring

end Frames

end RenewableSelfRevision.Recovery.Tape.Desk

