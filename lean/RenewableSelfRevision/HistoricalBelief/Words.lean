import RenewableSelfRevision.HistoricalBelief.Policy
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief
open Finset Filter Topology MeasureTheory
open scoped Matrix Classical

theorem words {T : Type*} [Fintype T] (n : ℕ) (g : List T → ℝ) :
    (∑ w : Fin (n+1) → T,g (List.ofFn w)) =
      ∑ v : Fin n → T,∑ x,g (x::List.ofFn v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => T)) (fun w => g (List.ofFn w)),
    Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro x _
  simp [Fin.consEquiv,List.ofFn_succ]

namespace Camera
variable {S A O : Type*} [Fintype S] [Fintype O] [Fintype A]
    (D : Camera S A O) (π : Policy A O) (b : Belief S)

def factor : List (A × O) → ℝ
  | [] => 1
  | (a,_)::h => factor h * π.k h a

def branch (h : List (A × O)) := factor π h * D.weight b h

def raw (h : List (A × O)) : S → ℝ := factor π h • D.joint b h

theorem step (h : List (A × O)) (a : A) (o : O) :
    D.raw π b ((a,o)::h) = π.k h a • (D.raw π b h ᵥ* D.K a o) := by
  rw [raw,raw,factor,joint,Matrix.smul_vecMul,smul_smul,mul_comm]

theorem branch_nn (h : List (A × O)) : 0 ≤ D.branch π b h := by
  induction h with
  | nil => simp [branch,factor,weight]
  | cons w t ih =>
    obtain ⟨a,o⟩ := w
    rw [branch,factor,weight,mul_mul_mul_comm]
    exact mul_nonneg ih (mul_nonneg ((π.law _).nn _) (D.problem.nonneg _ _ _))

theorem state_law (h : List (A × O)) :
    D.raw π b h = D.branch π b h • (D.stream b h).val := by
  rw [raw,forward,smul_smul,branch]

theorem sum_states (h : List (A × O)) :
    ∑ i,D.raw π b h i = D.branch π b h := by
  rw [state_law]
  simp only [Pi.smul_apply,smul_eq_mul,←mul_sum,(D.stream b h).property.sum,mul_one]

theorem output (u : Belief S → ℝ) (n k : ℕ) :
    (∑ h : Fin n → A × O,D.branch π b (List.ofFn h) *
      D.problem.play π u k (D.stream b (List.ofFn h)) (List.ofFn h)) =
      D.problem.play π u (n+k) b [] := by
  induction n generalizing k with
  | zero => simp [branch,factor,weight,stream]
  | succ n ih =>
    rw [show (n+1)+k=n+(k+1) by omega,←ih]
    rw [words n (fun w => D.branch π b w * D.problem.play π u k (D.stream b w) w)]
    apply sum_congr rfl
    intro w _
    rw [Fintype.sum_prod_type,Process.play,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro o _
    simp only [branch,factor,weight,stream,problem]
    ring

theorem finite_law (n : ℕ) :
    (∑ h : Fin n → A × O,∑ i,D.raw π b (List.ofFn h) i) = D.problem.alive π b n := by
  simp only [sum_states,Process.alive]
  simpa only [Process.play,mul_one,Nat.add_zero] using D.output π b (fun _ => 1) n 0

theorem infinite_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (live : ℕ → Set Ω) (hl : Antitone live) (hm : ∀ i, MeasurableSet (live i))
    (hr : ∀ n,μ.real (live n) = ∑ h : Fin n → A × O,∑ i,D.raw π b (List.ofFn h) i) :
    μ.real (⋂ n,live n) = D.problem.forever π b := by
  have he := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ:=μ) (fun i => (hm i).nullMeasurableSet)
    hl ⟨0,measure_ne_top μ _⟩)
  have hc : Antitone (fun n => μ.real (live n)) := fun _ _ h => measureReal_mono (hl h)
  have ht := tendsto_atTop_ciInf hc (show BddBelow (Set.range fun n => μ.real (live n)) from
    ⟨0,by rintro _ ⟨n,rfl⟩;exact measureReal_nonneg⟩)
  have hh : μ.real (⋂ n,live n) = ⨅ n,μ.real (live n) := tendsto_nhds_unique he ht
  simp only [hr,finite_law] at hh
  exact hh

end Camera
end RenewableSelfRevision.HistoricalBelief
