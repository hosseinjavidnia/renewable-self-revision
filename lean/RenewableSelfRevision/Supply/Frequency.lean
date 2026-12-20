import RenewableSelfRevision.Supply.Circuit

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {X W : Type} {F : Next X W} {A : Set X} {m : W → ℝ} {a b : ℝ}

def cycleMeans (A : Set X) (F : Next X W) (m : W → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ x ∈ A, ∃ w y,
    Walk F x w y ∧ N ≤ w.length ∧ (a-ε)*w.length ≤ score m w

variable [Fintype W]

theorem attainable_iff :
    cycleMeans A F m a ↔ ∀ b < a, high A F m b := by
  constructor
  · intro h b hb C
    obtain ⟨N,hN⟩ := exists_nat_gt (C/((a-b)/2))
    have ha : 0 < (a-b)/2 := half_pos (sub_pos.mpr hb)
    obtain ⟨x,hx,w,y,hw,hn,hs⟩ := h _ ha N
    have hh := (div_lt_iff₀ ha).mp (hN.trans_le (Nat.cast_le.mpr hn))
    refine ⟨x,hx,w,y,hw,?_⟩
    linarith
  intro h ε he N
  obtain ⟨C,hC⟩ := deficit m (a-ε) N
  obtain ⟨x,hx,w,y,hw,hs⟩ := h _ (sub_lt_self _ he) (max 0 C)
  exact ⟨x,hx,w,y,hw,le_of_not_ge (fun hn => hs.not_ge
    ((hC w hn).trans (add_le_add_left (le_max_right _ _) _))),
    (le_add_of_nonneg_right (le_max_left _ _)).trans hs.le⟩

theorem repeated_frequency {w : List W} (hw : circuit A F w) (m : W → ℝ) :
    cycleMeans A F m (score m w / w.length) :=
  attainable_iff.mpr fun _ hb => repeat_high hw
    ((lt_div_iff₀ (by exact_mod_cast hw.1 : 0 < (w.length : ℝ))).mp hb)

variable [Fintype X]

theorem frequency (m : W → ℝ) (A : Set X) (F : Next X W) :
    (¬ ∃ a, cycleMeans A F m a) ∨ ∃ w, circuit A F w ∧ w.length ≤ Fintype.card X ∧
      IsGreatest {a | cycleMeans A F m a} (score m w / w.length) := by
  by_cases h : ∃ a, cycleMeans A F m a
  swap; exact Or.inl h
  obtain ⟨a,ha⟩ := h
  obtain ⟨u,hu,hl,_⟩ := high_iff.mp
    (attainable_iff.mp ha (a-1) (sub_lt_self _ one_pos))
  let C := (words W (Fintype.card X)).filter (circuit A F)
  have he (v) : v ∈ C ↔ circuit A F v ∧ v.length ≤ Fintype.card X := by
    simp [C,word_iff,and_comm]
  obtain ⟨w,hw,hmax⟩ := exists_max_image C (fun v => score m v / v.length)
    ⟨u,(he _).mpr ⟨hu,hl⟩⟩
  obtain ⟨hc,hn⟩ := (he _).mp hw
  refine Or.inr ⟨w,hc,hn,repeated_frequency hc m,fun b hb => ?_⟩
  by_contra! h
  obtain ⟨v,hv,hl',hg⟩ := high_iff.mp (attainable_iff.mp hb _ h)
  exact ((lt_div_iff₀ (by exact_mod_cast hv.1 : 0 < (v.length:ℝ))).mpr hg).not_ge
    (hmax v ((he _).mpr ⟨hv,hl'⟩))

end RenewableSelfRevision.Supply
