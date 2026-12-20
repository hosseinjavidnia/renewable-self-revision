import RenewableSelfRevision.Ensemble.Rejection

open Set Real MeasureTheory
noncomputable section
namespace RenewableSelfRevision.Ensemble.Pilot
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E S : Set Ω} {T : ℕ → Set Ω}

omit [MeasurableSpace Ω] in
theorem left (E : Set Ω) (T : ℕ → Set Ω) (n : ℕ) : intact E T n ⊆ E := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact inter_subset_left.trans ih

/-- S is current and next service. E includes unperturbed changed service,
its renewed entry, impact and the next opportunity. Any individual first
failure position needs the stated passive support. -/
theorem first_loss (hS : MeasurableSet S) (hE : MeasurableSet E)
    (hT : ∀ i, MeasurableSet (T i)) {m : ℕ} {b : ℝ}
    (h : ∀ i < m, b * μ.real (intact E T i \ T i) ≤
      μ.real (S ∩ (intact E T i \ T i))) :
    b * μ.real (E \ intact E T m) ≤ μ.real (S ∩ (E \ intact E T m)) := by
  induction m with
  | zero => simp [intact]
  | succ i ih =>
    have hm : MeasurableSet (intact E T i) := by
      clear h ih
      induction i with
      | zero => exact hE
      | succ i hi => exact hi.inter (hT i)
    have he : E \ intact E T (i+1) = (E \ intact E T i) ∪ (intact E T i \ T i) := by
      have := left E T i
      rw [intact]
      grind
    have hd : Disjoint (E \ intact E T i) (intact E T i \ T i) :=
      disjoint_left.mpr fun _ h h' => h.2 h'.1
    rw [he,measureReal_union hd (hm.diff (hT i)),inter_union_distrib_left,
      measureReal_union (hd.mono inter_subset_right inter_subset_right)
        (hS.inter (hm.diff (hT i))),mul_add]
    exact add_le_add (ih (fun j hj => h j (by omega))) (h i (by omega))

theorem rejection (hS : MeasurableSet S) (hE : MeasurableSet E)
    (hT : ∀ i, MeasurableSet (T i))
    {m : ℕ} {b M θ q u ζ : ℝ} (hb : 0 ≤ b) (hz : ζ ∈ Icc (0:ℝ) 1)
    (hM : M*θ*q*u ≤ μ.real E)
    (hh : ∀ i < m, μ.real (intact E T (i+1)) ≤ (1-ζ)*μ.real (intact E T i))
    (h : ∀ i < m, b * μ.real (intact E T i \ T i) ≤
      μ.real (S ∩ (intact E T i \ T i))) :
    M*θ*(1-(1-ζ)^m)*q*u*b ≤ μ.real (S ∩ (E \ intact E T m)) := by
  have hw := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hz.2)
    (sub_le_self 1 hz.1) (n:=m))
  have he := (mul_le_mul_of_nonneg_left hM hw).trans (detect E T m hz.2 hh).2
  exact le_trans (by apply le_of_eq; ring)
    ((mul_le_mul_of_nonneg_left he hb).trans (first_loss hS hE hT h))
end RenewableSelfRevision.Ensemble.Pilot
