import RenewableSelfRevision.HistoricalBelief.Build

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Construction
open MeasureTheory Set
open scoped ENNReal Classical
variable {S A O : Type*} [Fintype S] [Fintype A] [Fintype O]
    (D : Camera S A O) (π : Policy A O) (b : Belief S) (J : A → S → ℝ)

omit [Fintype A] in
theorem noTarget : legal D 0 := by
  refine ⟨fun _ _ => le_rfl,fun a i => ?_⟩
  simpa [Camera.loss] using sub_nonneg.mpr (D.sub a i)

variable [MeasurableSpace (Outcome S A O)] [MeasurableSingletonClass (Outcome S A O)]

def survives (n : ℕ) := (path D π b 0 (noTarget D)).real
  ((realize D π b 0 (noTarget D)).active n)

def persists := (path D π b 0 (noTarget D)).real
  (⋂ n,(realize D π b 0 (noTarget D)).active n)

theorem identity : persists D π b = D.problem.forever π b :=
  (realize D π b 0 (noTarget D)).infinite

theorem finite [Nonempty A] (n : ℕ) :
    IsGreatest (Set.range fun κ => survives D κ b n) (D.problem.V n b) := by
  have he (κ : Policy A O) : survives D κ b n = D.problem.alive κ b n :=
    ((realize D κ b 0 (noTarget D)).live n).trans (D.finite_law κ b n)
  simp_rw [he]
  exact D.problem.maximum n b

theorem stationary [Nonempty A] [MeasurableSpace A] :
    ∃ p : Belief S → A,Measurable p ∧ ∀ z,
      persists D (D.problem.rule z (fun _ => p)) z = D.problem.value z ∧
      IsGreatest (Set.range fun κ => persists D κ z) (D.problem.value z) := by
  simp_rw [identity]
  exact D.problem.optimal

theorem criterion [Nonempty A] [MeasurableSpace A] :
    0 < D.problem.value b ↔ ∃ κ,0 < persists D κ b := by
  obtain ⟨p,_,hp⟩ := stationary D
  constructor
  · intro hv
    exact ⟨_,(hp b).1.symm ▸ hv⟩
  rintro ⟨κ,hκ⟩
  exact hκ.trans_le ((hp b).2.2 (Set.mem_range_self κ))

variable (h : legal D J)

theorem first (n : ℕ) :
    (path D π b J h).real (hit S A O n) = D.flux π b J n :=
  (realize D π b J h).terminal n

theorem finiteHit (n : ℕ) :
    (path D π b J h).real (⋃ i ∈ Finset.range n,hit S A O i) =
    ∑ i ∈ Finset.range n,D.flux π b J i :=
  Hit.cdf _ _ _ (realize D π b J h).splitHit (realize D π b J h).hm
    (first D π b J h) n

theorem masses (n : ℕ) :
    path D π b J h (hit S A O n) = ENNReal.ofReal (D.flux π b J n) := by
  rw [←first D π b J h,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem eventual :
    path D π b J h (⋃ n,hit S A O n) = ENNReal.ofReal (∑' i,D.flux π b J i) := by
  have hs := (D.proper π b J h.1 h.2).1
  rw [measure_iUnion (f:=hit S A O) (realize D π b J h).splitHit (realize D π b J h).hm,
    ENNReal.ofReal_tsum_of_nonneg (D.flux_nn _ _ _ h.1) hs]
  exact tsum_congr (masses D π b J h)

theorem mean (hp : 0 < ∑' i,D.flux π b J i) :
    (∫⁻ ω, Hit.charged (hit S A O) ω ∂path D π b J h) /
      path D π b J h (⋃ n,hit S A O n) =
    (∑' i : ℕ,((i:ℝ≥0∞)+1)*ENNReal.ofReal (D.flux π b J i)) /
      ENNReal.ofReal (∑' i,D.flux π b J i) :=
  (Hit.conditional _ _ _ (realize D π b J h).splitHit (realize D π b J h).hm
    (masses D π b J h) hp (D.proper _ _ _ h.1 h.2).1.hasSum (D.flux_nn _ _ _ h.1)).2.2

end RenewableSelfRevision.HistoricalBelief.Construction
