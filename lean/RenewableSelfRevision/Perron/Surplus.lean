import RenewableSelfRevision.Perron.Bounded

/-! Uniform surplus rates, including nonfluctuating accompanying labels. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron
open Filter Finset Real Markov Markov.Law Block Reserve
open scoped Topology Classical
variable {S A I : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype I]
  (Q : Law S A) (L : I → S → A → List ℝ) (o : S)

abbrev Moving := {j : I // positiveCircuit Q (net (L j))}

def onlyMoving (j : Moving Q L) := L j.1

def meanSurplus : Prop := ∀ j : Moving Q L, Q.mean o (Q.row (net (L j))) < 0

def leastRoot (α : ℝ) : Prop :=
  (∃ j : Moving Q L, (shifted Q (net (L j)) α).eigen.root = 1) ∧
  ∀ (j : Moving Q L) t, 0 < t → (shifted Q (net (L j)) t).eigen.root = 1 → α ≤ t

omit [Fintype I] in
theorem per_label_root (hm : meanSurplus Q L o) (j : Moving Q L) :
    ∃! t, 0 < t ∧ (shifted Q (net (L j)) t).eigen.root = 1 := by
  obtain ⟨i,w,hw,hc,hp⟩ := j.2
  exact normalized_root _ o Q (hm j) i w ((Q.weightPath_pos ..).mpr hw) hc hp

theorem least_root_exists (hm : meanSurplus Q L o) (hne : Nonempty (Moving Q L)) :
    ∃! α, 0 < α ∧ leastRoot Q L α := by
  choose t ht htu using fun j => per_label_root Q L o hm j
  obtain ⟨j,_,hj⟩ := exists_min_image univ t univ_nonempty
  have he : leastRoot Q L (t j) := by
    refine ⟨⟨j,(ht j).2⟩,?_⟩
    intro k s hs hz
    rw [htu k s ⟨hs,hz⟩]
    exact hj k (mem_univ _)
  refine ⟨t j,⟨(ht j).1,he⟩,?_⟩
  rintro a ⟨ha,⟨k,hk⟩,h⟩
  exact le_antisymm (h j _ (ht j).1 (ht j).2) (he.2 k a ha hk)

omit [Nonempty S] in
theorem moving_only :
    ∀ᶠ B in atTop, ∀ n i,
      Q.probability n i (paid Q L B i 0) = Q.probability n i (paid Q (onlyMoving Q L) B i 0) := by
  have hh (j : I) : ∀ᶠ B in atTop, ∀ i w, Q.admissible i w →
      ¬positiveCircuit Q (net (L j)) → funded B B (Q.book (L j) i w) := by
    by_cases h : positiveCircuit Q (net (L j))
    · exact Eventually.of_forall fun _ _ _ _ hn => (hn h).elim
    · filter_upwards [bounded_reserve Q (L j) h] with B hB
      exact fun i w hw _ => hB i w hw
  filter_upwards [eventually_all.mpr hh] with B hB
  intro n i
  apply Q.expect_congr
  intro w _ hw
  have he : paid Q L B i 0 w ↔ paid Q (onlyMoving Q L) B i 0 w := by
    refine ⟨fun h j => h j.1,?_⟩
    intro h j
    by_cases hj : positiveCircuit Q (net (L j))
    · exact h ⟨j,hj⟩
    · simpa only [Pi.zero_apply,sub_zero] using hB j i w hw hj
  simp only [he]

theorem uniform_surplus {α δ : ℝ} (hd : 0 < δ) (hdα : δ < α)
    (hm : meanSurplus Q L o) (hα : leastRoot Q L α) :
    ∀ᶠ B in atTop, ∀ (n : ℕ) i,
      exp (-1) * exp (-exp (-(α-δ)*B)*n) ≤ Q.probability n i (paid Q L B i 0) ∧
      Q.probability n i (paid Q L B i 0) ≤ exp 1 * exp (-exp (-(α+δ)*B)*n) := by
  obtain ⟨j,hj⟩ := hα.1
  have hz (k : Moving Q L) : ∃ t, α-δ < t ∧
      (shifted Q (net (onlyMoving Q L k)) t).eigen.root = 1 := by
    obtain ⟨t,⟨ht,he⟩,_⟩ := per_label_root Q L o hm k
    exact ⟨t,lt_of_lt_of_le (sub_lt_self _ hd) (hα.2 k t ht he),he⟩
  have lo := uniform_lower Q (onlyMoving Q L) o (sub_pos.mpr hdα) hm hz
  have hi := uniform_upper Q (onlyMoving Q L) o (hd.trans hdα) hd j (hm j) hj
  filter_upwards [lo,hi,moving_only Q L,eventually_ge_atTop (0:ℝ)] with B hl hu he hB
  intro n i
  rw [he]
  exact ⟨hl n i 0 (fun _ => ⟨le_rfl, by simpa using div_nonneg hB (by norm_num : (0:ℝ) ≤ 3)⟩),
    hu n i 0 le_rfl⟩

end RenewableSelfRevision.Perron
