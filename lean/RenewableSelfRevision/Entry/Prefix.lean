import RenewableSelfRevision.Entry.Terminal

/-! A bounded bill or sublinear mark correction on entry. The score
can be a norm of a centered total or a signed one-sided deficit. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Upper Markov Markov.Law
open scoped Topology Classical
variable {S A : Type*}

def filtered (service : ℝ → S → List A → Prop) (score : S → List A → ℝ)
    (B ε : ℝ) (i : S) (w : List A) :=
  service B i w ∧ score i w ≤ w.length*ε

theorem absorb {m : ℕ → ℕ} {e : ℕ → ℝ}
    (hm : Clock m) (he : Tendsto (fun n : ℕ => e n / n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, n*ε + e n ≤ m n*(2*ε) ∧ m n*(ε/2)+e n ≤ n*ε := by
  have h1 := (hm.ratio.mul_const (2*ε)).sub he
  have h2 := (hm.ratio.mul_const (ε/2)).add he
  filter_upwards [h1.eventually_const_lt (show ε < 1*(2*ε)-0 by linarith),
    h2.eventually_lt_const (show 1*(ε/2)+0 < ε by linarith),eventually_gt_atTop 0]
    with n hu hl hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div,←sub_div,lt_div_iff₀' hp] at hu
  rw [div_mul_eq_mul_div,←add_div,div_lt_iff₀' hp] at hl
  exact ⟨le_sub_iff_add_le.mp hu.le,hl.le⟩

namespace Trial
variable (T : Trial S A) (p : S → List A → ℝ)
    (score : S → List A → ℝ) (service : ℝ → S → List A → Prop)

def EntryMark :=
  ∀ᶠ B in atTop, ∃ e : ℕ → ℝ, Tendsto (fun n : ℕ => e n / n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ w, List.length w = T.steps B n → 0 < p (T.start B n) w →
      |T.discrepancy B n w - score (T.start B n) w| ≤ e n

def UpperService :=
  ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ w, List.length w = T.steps B n →
    0 < p (T.start B n) w → T.admissible B n w → service B (T.start B n) w

def LowerService :=
  ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n in atTop, ∀ w, List.length w = T.steps B n → 0 < p (T.start B n) w →
      filtered service score B ε (T.start B n) w →
        T.admissible B n w ∧ δ ≤ T.terminal B n w

theorem bounded_bill (h : ∀ᶠ B in atTop, ∃ k : ℝ,
    ∀ᶠ n in atTop, ∀ w, List.length w = T.steps B n → 0 < p (T.start B n) w →
      |T.discrepancy B n w - score (T.start B n) w| ≤ k) :
    T.EntryMark p score := by
  filter_upwards [h] with B hb
  obtain ⟨k,hk⟩ := hb
  exact ⟨fun _ => k,tendsto_natCast_atTop_atTop.const_div_atTop k,hk⟩

theorem prefix_upper (hm : T.EntryMark p score) (hs : T.UpperService p service) :
    T.upper p (filtered service score) := by
  filter_upwards [T.clock,hm,hs] with B hc hb hs'
  obtain ⟨e,he,ht⟩ := hb
  filter_upwards [self_mem_nhdsWithin] with ε hε
  filter_upwards [ht,hs',absorb hc he (show 0 < ε from hε)] with n h1 h2 h3 w hw hp ha
  refine ⟨h2 w hw hp ha.1,?_⟩
  rw [hw]
  exact le_trans (by linarith [(abs_le.mp (h1 w hw hp)).1,ha.2]) h3.1

theorem prefix_lower (hm : T.EntryMark p score) (hs : T.LowerService p score service) :
    T.lower p (filtered service score) := by
  filter_upwards [T.clock,hm,hs] with B hc hb hs'
  obtain ⟨e,he,ht⟩ := hb
  filter_upwards [self_mem_nhdsWithin,narrow.eventually hs'] with ε hε hh
  obtain ⟨δ,hd,hδ⟩ := hh
  refine ⟨δ,hd,?_⟩
  filter_upwards [ht,hδ,absorb hc he (show 0 < ε from hε)] with n h1 h2 h3 w hw hp hf
  obtain ⟨ha,hg⟩ := h2 w hw hp hf
  refine ⟨⟨ha,?_⟩,hg⟩
  have hc' := hf.2
  rw [hw] at hc'
  exact le_trans (by linarith [(abs_le.mp (h1 w hw hp)).2]) h3.2

theorem prefix_bounds [Fintype A] {b c : ℝ}
    (h : Bounds p (filtered service score) b c)
    (hm : T.EntryMark p score) (hu : T.UpperService p service)
    (hl : T.LowerService p score service) :
    Estimates (T.result p) b c :=
  T.terminal_estimates p h.nn h.upper h.lower
    (T.prefix_upper p score service hm hu) (T.prefix_lower p score service hm hl)

end Trial
end RenewableSelfRevision.Entry
