import RenewableSelfRevision.Missed.Value

/-! Equality of the storage test for causal alternatives and for the
reference, with the extra condition needed at a positive-mean line. -/
noncomputable section
namespace RenewableSelfRevision.Missed
open Filter Finset Topology Markov Markov.Law Real Soft Transport Perron.Block Reserve
open scoped Classical
variable {S A X V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (M : Perron.Block S A) (R : Routes M.eigen.law V) (o : S)
    {p B K c d : ℝ} {n : ℕ}

local notation "Q" => R.lifted o
local notation "Z" => R.Lift o
local notation "T" => M.eigen.law
local notation "λ₀" => M.eigen.root

variable {M R o} (D : Menu M R o X) (W : ℝ → ℕ → ℝ)

def Common (p : ℝ) :=
  ∃ d : ℝ, 0 < d ∧ ∀ B ≥ 0, ∃ (H : ℝ) (f : Z → X → ℝ),
    0 < H ∧ (∀ i x, f i x ≤ H) ∧ Potential Q (D.rule B) p d f

def Guarded (p : ℝ) :=
  ∀ l, 0 < drift M R o l → (∃ K, D.bounded l K) ∨ Common D p

variable {W D}

theorem Available.strict_factor (h : Available D W p) (hB : 0 ≤ B)
    (hc : 0 < c) (hu : ∀ n : ℕ, dominates Q (D.rule B) p 0 n (c * exp (-d*n))) :
    factor (W B) ≤ λ₀ * exp (-d) := by
  obtain ⟨C,hC,hh⟩ := h.convert
  refine scale M.eigen.pos (mul_pos hC hc) (h.nonneg hB) fun n => ?_
  rw [mul_assoc]
  exact hh _ hB n _ (by positivity) (hu n)

theorem Available.cut_gap (h : Available D W p) (hf : ¬R.Cut) :
    ∃ d : ℝ, 0 < d ∧ ∀ B ≥ 0, factor (W B) ≤ λ₀ * exp (-d) := by
  obtain ⟨N,b,hN,hb,hu⟩ := R.uniform_failure hf
  have hp := sub_pos.mpr h.strict
  refine ⟨(1-p)*b/N,by positivity,fun B hB => h.strict_factor hB (exp_pos ((1-p)*b)) ?_⟩
  apply from_block (D.test hB h.nn h.strict) h.nn h.strict.le hN hb.le
  exact fun i x => (D.replaceable_test _ _ _ _).trans (hu _ _ _)

theorem Available.mean_gap (h : Available D W p) (hg : Guarded D p)
    (l : R.Label o) (hf : 0 < drift M R o l) :
    ∃ d : ℝ, 0 < d ∧ ∀ B ≥ 0, factor (W B) ≤ λ₀ * exp (-d) := by
  rcases hg l hf with ⟨K,hK⟩|⟨d,hd,hf'⟩
  · obtain ⟨s,d,H,hs,hd,_,hu⟩ := gain (X:=X) Q (net (R.lists o l)) (R.start o) h.nn h.strict hf K
    refine ⟨d,hd,fun B hB => h.strict_factor hB (exp_pos (s*(B+2*H))) ?_⟩
    intro n i x v hv
    refine (hu _ _ (D.carries hB l hK) n i x v hv).trans ?_
    rw [← exp_add,exp_le_exp,neg_mul,sub_eq_add_neg]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (D.fits B hB i x (R.labels o i l)).2 _) hs.le) _
  · refine ⟨d,hd,?_⟩
    intro B hB
    obtain ⟨H,f,hH,hh,hu⟩ := hf' B hB
    refine h.strict_factor hB hH ?_
    intro n i x v hv
    exact (potential Q _ h.nn hu hv).trans (mul_le_mul_of_nonneg_right (hh _ _) (exp_pos _).le)

theorem Available.criterion (h : Available D W p) (hg : Guarded D p) :
    IsLUB ((fun B => factor (W B)) '' Set.Ici 0) λ₀ ↔ Passing M R o := by
  constructor
  · intro hm
    by_contra hf
    obtain ⟨d,hd,hu⟩ : ∃ d : ℝ, 0 < d ∧ ∀ B ≥ 0, factor (W B) ≤ λ₀ * exp (-d) := by
      by_cases hc : R.Cut
      · obtain ⟨l,hl⟩ := not_forall.mp (fun h' => hf ⟨hc,h'⟩)
        exact h.mean_gap hg l (not_le.mp hl)
      exact h.cut_gap hc
    have hh := hm.2 (show λ₀ * exp (-d) ∈ upperBounds _ from by
      rintro _ ⟨B,hB,rfl⟩
      exact hu B hB)
    exact (mul_lt_of_lt_one_right M.eigen.pos (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))).not_ge hh
  · intro hp
    constructor
    · rintro _ ⟨B,hB,rfl⟩
      exact h.upper hB
    · intro a ha
      apply ((Routed.service_criterion M R o).mpr hp).2
      rintro _ ⟨B,hB,rfl⟩
      exact (h.lower hB).trans (ha (show factor (W B) ∈ _ from ⟨B,hB,rfl⟩))

theorem Available.saturation (h : Available D W p) (hc : R.Cut)
    (hw : ∀ l, ¬Perron.positiveCircuit Q (net (R.lists o l))) :
    ∀ᶠ B in atTop, factor (W B) = λ₀ := by
  filter_upwards [bounded_identity M R o hc hw,eventually_ge_atTop (0:ℝ)] with B hb hB
  refine le_antisymm (h.upper hB) (le_trans ?_ (h.lower hB))
  rw [funext hb]
  exact (M.unrestricted_rate o).limsup_eq.ge

end RenewableSelfRevision.Missed
