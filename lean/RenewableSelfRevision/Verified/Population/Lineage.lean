import RenewableSelfRevision.Verified.Population.Paths
import RenewableSelfRevision.Verified.Population.Survival

/-! No single individual can explain all the unbounded event depths.
A countable null union handles every possible starting address at once. -/
noncomputable section
namespace Population
open ProbabilityTheory MeasureTheory Filter Set Topology Real

def chain (p : ℝ) : ℕ → Set Tree
  | 0 => univ
  | n+1 => one p (chain p n)

theorem chain_prob {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1) (n : ℕ) :
    MeasurableSet (chain p n) ∧ law.real (chain p n) = p^n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    refine ⟨one_meas _ ih.1,?_⟩
    rw [chain,one_prob ⟨hp.1,hp.2.le⟩ ih.1,ih.2,pow_succ']

theorem tree_law (i : Node) : MeasurePreserving (fun w => Model.below w i) law law := by
  induction i with
  | nil => exact MeasurePreserving.id _
  | cons b i ih => exact ih.comp (child b)

def mortal (p : ℝ) (w : Tree) := ∀ i : Node, ∃ n : ℕ, p < (w (i++List.replicate n false)).2

theorem mortal_ae {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1) : ∀ᵐ w ∂law, mortal p w := by
  have hh (n : ℕ) (w : Tree) (h : ∀ k, (w (List.replicate k false)).2 ≤ p) :
      w ∈ chain p n := by
    induction n generalizing w with
    | zero => exact mem_univ _
    | succ n ih =>
      refine ⟨h 0,ih (sub false w) (fun k => ?_)⟩
      simpa only [List.replicate_succ] using h (k+1)
  unfold mortal
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  apply (measureReal_eq_zero_iff).mp
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hp.1 hp.2)
  intro n
  rw [←(chain_prob hp n).2,←(tree_law i).measureReal_preimage
    (chain_prob hp n).1.nullMeasurableSet]
  refine measureReal_mono ?_
  intro w h
  exact hh n (Model.below w i) fun k => le_of_not_gt fun h' => h ⟨k,h'⟩

theorem mortal_sub {p : ℝ} {w : Tree} (h : mortal p w) (b : Bool) :
    mortal p (sub b w) := fun i => h (b::i)

namespace Model
variable {S : Type} (P : Model S)

theorem edge {s : Option S} {w : Tree} (h : P.deep s w) :
    P.deep (P.update s w false) (sub false w) ∨
    P.deep (P.update s w true) (sub true w) := by
  by_contra hn
  unfold deep at hn
  push Not at hn
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := hn
  obtain ⟨i,hi,hx⟩ := h (m+n+1)
  cases i with
  | nil => simp at hi
  | cons b i =>
    simp only [List.length_cons] at hi
    cases b
    · exact hx (hm i (by omega))
    · exact hx (hn i (by omega))

def generations (s : Option S) (w : Tree) :=
  ∀ n : ℕ, ∃ i : Node, n ≤ i.count true ∧ P.state s w i ≠ none

theorem descendants {p : ℝ}
    (hstep : ∀ (s : Option S) w, P.update s w false ≠ none → (root w).2 ≤ p)
    {s : Option S} {w : Tree} (h : P.deep s w) (hm : mortal p w) :
    P.generations s w := by
  intro n
  induction n generalizing s w with
  | zero => exact ⟨[],le_rfl,P.present h⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := hm []
    simp only [List.nil_append] at hk
    induction k generalizing s w with
    | zero =>
      rcases P.edge h with hf | ht
      · exact (hk.not_ge (hstep s w (P.present hf))).elim
      · obtain ⟨i,hi,hx⟩ := ih ht (mortal_sub hm true)
        exact ⟨true::i,by simp [hi],hx⟩
    | succ k ir =>
      rcases P.edge h with hf | ht
      · have hk' : p < (sub false w (List.replicate k false)).2 := by
          simpa only [List.replicate_succ] using hk
        obtain ⟨i,hi,hx⟩ := ir hf (mortal_sub hm false) hk'
        exact ⟨false::i,by simpa using hi,hx⟩
      · obtain ⟨i,hi,hx⟩ := ih ht (mortal_sub hm true)
        exact ⟨true::i,by simp [hi],hx⟩

theorem arbitrarily_late {s : Option S} {w : Tree} (h : P.generations s w) (hg : P.good w)
    (n : ℕ) (T : ℝ) : ∃ i : Node, n ≤ i.count true ∧ P.state s w i ≠ none ∧ T < P.stamp s w i := by
  obtain ⟨m,hm⟩ := ((hg s T).1.image (List.count true)).bddAbove
  obtain ⟨i,hi,hx⟩ := h (m+n+1)
  exact ⟨i,by omega,hx,lt_of_not_ge (fun he =>
    (show ¬i.count true ≤ m by omega) (hm ⟨i,⟨hx,he⟩,rfl⟩))⟩

end Model
end Population
