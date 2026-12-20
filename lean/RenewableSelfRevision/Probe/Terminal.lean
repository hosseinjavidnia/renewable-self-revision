import RenewableSelfRevision.Probe.Law

/-! A bounded stock obligation at the end of the hypothetical probe is
sandwiched pathwise. We insert and immediately reverse a test withdrawal
after every transaction only for the lower comparison. -/
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Markov Markov.Law Reserve Service
open scoped Classical
variable {S A ι E : Type*} [Fintype A] [Fintype S] [Fintype ι]
  (Q : Law S A) {m B s : ℝ} {w : List A} {i : S}

def tightened (L : S → A → List ℝ) (m : ℝ) (i : S) (a : A) :=
  L i a ++ [m,-m]

omit [Fintype S] in
theorem inserted (L : S → A → List ℝ) (hm : 0 ≤ m)
    (hw : w ≠ []) (hs : 0 ≤ B-s)
    (h : funded B s (Q.book (tightened L m) i w)) :
    funded B s (Q.book L i w ++ [m]) := by
  induction w generalizing s i with
  | nil => exact (hw rfl).elim
  | cons a w ih =>
    rw [book,tightened,List.append_assoc,paid_join] at h
    rw [book,List.append_assoc,paid_join]
    refine ⟨h.1,?_⟩
    cases w with
    | nil =>
      simp only [book,List.append_nil] at h ⊢
      exact ((paid_join B _ [m] [-m]).mp h.2).1
    | cons a' w =>
      have hn := end_nonneg hs (L i a)
      have hd := ((paid_join B _ [m,-m] _).mp h.2).2
      have eq : run (B-(B-run (B-s) (L i a))) [m,-m] = run (B-s) (L i a) := by
        rw [sub_sub_cancel,run,run,run,max_eq_right (add_nonneg hn hm),
          add_neg_cancel_right,max_eq_right hn]
      rw [eq] at hd
      exact ih (by simp) (by rwa [sub_sub_cancel]) hd

def finalTest (L : ι → S → A → List ℝ) (m : ι → ℝ)
    (T B : ℝ) (x : ι → ℝ) (i : S) :=
  Q.probability (horizon T B) i fun w =>
    ∀ j, funded B (B-B*x j) (Q.book (L j) i w ++ [m j])

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (o : S) (Y : S → A → E) (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
    {T : ℝ}

theorem with_terminal (he : ∀ j i a, net (L j) i a = ℓ j (Y i a))
    (hT : 0 < T) (hy : Q.center o (Q.row Y) = 0)
    (hv : fluctuates ℓ (Q.driver o (Q.correct o Y))) (m : ι → ℝ) (hm : 0 ≤ m) :
    uniform (response ℓ (Q.driver o (Q.correct o Y)) T) (finalTest Q L m T) := by
  let L' := fun j => tightened (L j) (m j)
  have he' : ∀ j i a, net (L' j) i a = ℓ j (Y i a) := by
    intro j i a
    rw [← he]
    simp [net,L',tightened]
  intro ε hp
  have ht : Tendsto (horizon T) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).atTop_mul_const hT)
  filter_upwards [uniform_limit Q o Y L ℓ he hT hy hv ε hp,
    uniform_limit Q o Y L' ℓ he' hT hy hv ε hp,ht.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℝ)] with B h1 h2 h3 hB i x hx
  have hl : trial Q L' T B x i ≤ finalTest Q L m T B x i :=
    Q.probability_mono fun w hw h j => inserted Q (L j) (hm j)
      (List.ne_nil_of_length_pos (hw.symm ▸ h3))
      (by rw [sub_sub_cancel]; exact mul_nonneg hB.le (hx.1 j)) (h j)
  have hu : finalTest Q L m T B x i ≤ trial Q L T B x i :=
    Q.probability_mono fun w _ h j => ((paid_join ..).mp (h j)).1
  exact abs_lt.mpr ⟨((abs_lt.mp (h2 i x hx)).1).trans_le (sub_le_sub_right hl _),
    (sub_le_sub_right hu _).trans_lt ((abs_lt.mp (h1 i x hx)).2)⟩

end RenewableSelfRevision.Probe
