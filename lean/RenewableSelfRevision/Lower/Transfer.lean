import RenewableSelfRevision.Lower.Approx

/-! Compact-price transfer for the actual finite path measures. A choice
of next offset is needed only on finite alphabets, so no regularity of
the offset update is used here. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Filter Topology MeasureTheory
open scoped Classical InnerProductSpace
variable {S A κ X E V : Type*} [Fintype S] [Fintype A] [Fintype κ]
    [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : Law S A) (o : S) (M : S → A → E)
    (L : κ → S → A → List ℝ)
    {T : ℝ} (ht : 0 < T) (G : Set (X × C(Time T,E)))
    (J : E →L[ℝ] V) (update : X → C(Time T,E) → X)

def tubeWeight (x : X) (z : V) :=
  ∫ w, returnWeight G (readMark ht.le J) x z w ∂Wiener.window (Q.driver o M) T

omit [CompactSpace X] [FirstCountableTopology X] [FiniteDimensional ℝ V] in
theorem tube_integrable (hG : IsOpen G) (x : X) (z : V) :
    Integrable (returnWeight G (readMark ht.le J) x z) (Wiener.window (Q.driver o M) T) := by
  let f : C(Time T,E) → X × C(Time T,E) := fun w => (x,w)
  have he : returnWeight G (readMark ht.le J) x z =
      (f ⁻¹' G).indicator (Wiener.terminalWeight ht.le (price J z)) := by
    funext w
    by_cases hw : (x,w) ∈ G
    · rw [returnWeight,Set.indicator_of_mem hw,Set.indicator_of_mem (show w ∈ f ⁻¹' G from hw)]
      rfl
    · rw [returnWeight,Set.indicator_of_notMem hw,Set.indicator_of_notMem
          (show w ∉ f ⁻¹' G from hw)]
  rw [he]
  exact (Wiener.terminal_integrable _ _ _).indicator (hG.preimage (by unfold f; fun_prop)).measurableSet

def selected (C r : ℝ) (k : ℕ) (s : S × X) :=
  windowMass (next Q M C update) (massAt Q M L G C) (markAt Q M ht.le J C) r k s 0

theorem selected_lower (hm : ∀ i, Q.row M i = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (hG : IsOpen G) {c : ℝ} (hc : 0 < c)
    (hw : ∀ x z, c * Real.exp (‖z‖ / 2) ≤ tubeWeight Q o M ht G J x z) :
    ∀ᶠ C in atTop, ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ s,
      (c / 2 * Real.exp (-η)) ^ k / 2 ≤ selected Q M L ht G J update C (k*η) k s := by
  apply eventually_iff_seq_eventually.mpr
  intro b hb
  refine repeated_blocks_from_weak_limit
    (μ := Q.limitLaw (T := T) M o) (μn := fun n i => Q.sequenceLaw (T := T) M i (b n))
    (fun i => (Q.row_invariance o i M hm ht.le).comp hb) hG
    (J := readMark ht.le J) (by unfold readMark; fun_prop)
    (tube_integrable Q o M ht G J hG) (fun _ _ _ _ => Q.distribution_integrable ..)
    hc hw (S := fun _ => S × X) (A := fun n => Letters A T (b n))
    (fun n => next Q M (b n) update) (fun n => massAt Q M L G (b n))
    (fun n => markAt Q M ht.le J (b n)) (fun _ => Prod.snd) (fun _ => Prod.fst)
    (fun _ _ _ => mass_nn ..) (fun _ _ => row_le_one ..)
    (fun n => mark_bound (X := X) Q M ht.le J (b n)) ?_
  intro R hr ε he
  exact hb.eventually (row_approx Q M L ht.le G J o hL ht hm hr he)

end RenewableSelfRevision.Lower
