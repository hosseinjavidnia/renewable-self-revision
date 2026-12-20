import RenewableSelfRevision.Boundary.Kernel

/-! The terminal score in the experiment is nonnegative. It has a
meaning even at an infinite initial measure. Here the integrals,
branch sums and finite maxima can all be infinite. -/
noncomputable section
namespace RenewableSelfRevision.Boundary.Experiment
open MeasureTheory Finset
open scoped ENNReal Classical
variable {A O S M : Type*} [Fintype O] [MeasurableSpace S]
    (E : Experiment A O S) (W : S → ℝ≥0∞) {n : ℕ}

def lawful (t : Tree A O n) (H : History A O) :=
  (E.objective (fun _ => 0)).legal t H

def optimum : ℕ → History A O → Measure S → ℝ≥0∞
  | 0, _, μ => ∫⁻ x, W x ∂μ
  | n+1, H, μ => (E.menu H).allowed.sup
      fun a => ∑ o, optimum n ((a,o)::H) (E.update H a o μ)

theorem ceiling {t : Tree A O n} {H : History A O} (h : E.lawful t H) (μ : Measure S) :
    (∫⁻ x, W x ∂E.stopped t H μ) ≤ E.optimum W n H μ := by
  induction t generalizing H μ with
  | stop => exact le_rfl
  | @issue n a t ih =>
    rw [lawful,Plant.legal] at h
    rw [stopped,lintegral_finset_sum_measure,optimum]
    refine le_trans ?_ (le_sup (s:=(E.menu H).allowed)
      (f:=fun b => ∑ o, E.optimum W n ((b,o)::H) (E.update H b o μ)) h.1)
    exact sum_le_sum fun o _ => ih o (h.2 o) _

theorem attained (n : ℕ) (H : History A O) (μ : Measure S) :
    ∃ t : Tree A O n, E.lawful t H ∧
      (∫⁻ x, W x ∂E.stopped t H μ) = E.optimum W n H μ := by
  induction n generalizing H μ with
  | zero => exact ⟨.stop,by simp [lawful,Plant.legal],rfl⟩
  | succ n ih =>
    rw [optimum]
    obtain ⟨a,ha,he⟩ := exists_mem_eq_sup _ (E.menu H).exists_action
      (fun a => ∑ o, E.optimum W n ((a,o)::H) (E.update H a o μ))
    choose t ht ht' using fun o => ih ((a,o)::H) (E.update H a o μ)
    refine ⟨.issue a t,?_,?_⟩
    · rw [lawful,Plant.legal]
      exact ⟨ha,ht⟩
    rw [stopped,lintegral_finset_sum_measure,he]
    exact sum_congr rfl fun o _ => ht' o

theorem exact_value (n : ℕ) (H : History A O) (μ : Measure S) :
    IsGreatest {v | ∃ t : Tree A O n, E.lawful t H ∧
        (∫⁻ x, W x ∂E.stopped t H μ) = v} (E.optimum W n H μ) := by
  refine ⟨E.attained W _ _ _,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact E.ceiling W ht μ

theorem mix {H : History A O} {p : A → ℝ≥0∞} (ht : ∑ a ∈ (E.menu H).allowed, p a = 1)
    (n : ℕ) (μ : Measure S) (F : A → O → ℝ≥0∞)
    (hf : ∀ a ∈ (E.menu H).allowed, ∀ o,
      F a o ≤ E.optimum W n ((a,o)::H) (E.update H a o μ)) :
    (∑ a ∈ (E.menu H).allowed, p a * ∑ o, F a o) ≤ E.optimum W (n+1) H μ := by
  have hb (a : A) (ha : a ∈ (E.menu H).allowed) :
      ∑ o, F a o ≤ E.optimum W (n+1) H μ := by
    rw [optimum]
    exact (sum_le_sum (fun o _ => hf a ha o)).trans (le_sup (f:=fun b =>
      ∑ o, E.optimum W n ((b,o)::H) (E.update H b o μ)) ha)
  refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hb a ha) (zero_le (p a))).trans ?_
  rw [←sum_mul,ht,one_mul]

theorem paid_value (D : Menu (Table A O M)) (n : ℕ) (H : History A O) (μ : Measure S)
    (h : ∀ C ∈ D.allowed, E.lawful (C.compile n) H) :
    ∃ v, IsGreatest {u | ∃ C ∈ D.allowed, (∫⁻ x, W x ∂E.stopped (C.compile n) H μ) = u} v ∧
      v ≤ E.optimum W n H μ := by
  let f (C : Table A O M) := ∫⁻ x, W x ∂E.stopped (C.compile n) H μ
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup _ D.exists_action f
  refine ⟨D.allowed.sup f,⟨⟨a,ha,he.symm⟩,?_⟩,he.trans_le (E.ceiling W (h _ ha) μ)⟩
  rintro _ ⟨c,hc,rfl⟩
  exact le_sup (f:=f) hc

end RenewableSelfRevision.Boundary.Experiment
