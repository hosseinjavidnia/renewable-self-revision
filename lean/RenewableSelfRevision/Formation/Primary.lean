import RenewableSelfRevision.Formation.Exit

open RenewableSelfRevision.Perron RenewableSelfRevision.Markov RenewableSelfRevision.Markov.Law RenewableSelfRevision.Reserve RenewableSelfRevision.Entry
open Finset Real Filter Topology
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (o : S) (J : S → A → ℝ) {reserve : ℝ}

/-- Up to the first permanent loss, the experiment has the same physical
return law. An exit at period j+1 can earn at most one change. All later
service is passive and earns none. -/
def firstLoss (i : S) (reserve : ℝ) (fresh : Bool) (B ε : ℝ) (n j : ℕ) :=
  let r := s.rate P.eigen.law o J fresh
  s.play P J B reserve r fresh true (fun z => n*(r-ε) ≤ z+j*r+1) j i 1 0 * s.b^(n-1-j)

def ceiling (i : S) (reserve : ℝ) (fresh : Bool) : Experiment :=
  fun B ε n => s.observed P o J i reserve fresh true (width false) B ε n +
    ∑ j ∈ range n, s.firstLoss P o J i reserve fresh B ε n j

theorem upper_exit (fresh : Bool) (i : S) (hr : reserve ∈ Set.Icc (0:ℝ) 1)
    (hj : ∀ i a, J i a = 0 ∨ J i a = 1)
    (hm : ∃ i a, 0 < P.p i a ∧ J i a = 1) :
    ∀ a > -s.amount P.eigen.law o J fresh, EventuallyBelow
      (s.ceiling P o J i reserve fresh) (log s.R) a := by
  have hh : s.b < s.R := by
    unfold R a c
    linarith [mul_pos s.hu (sub_pos.mpr s.hv)]
  let X := s.observed P o J i reserve fresh true (width false)
  let r := s.rate P.eigen.law o J fresh
  have hμ : 0 < Sensitivity.mean J o P.eigen.law := by
    obtain ⟨i,a,hp,hj'⟩ := hm
    exact (marked P.eigen.law o J hj ⟨i,a,(P.eigen.q_pos i a).mpr hp,hj'⟩).1
  have hpos : 0 < r := by
    have := s.dpos
    unfold r rate
    split <;> positivity
  · apply exit_upper X _ s.hb hh (s.estimates P o J fresh true false i hj hm hr)
    filter_upwards with B
    filter_upwards [self_mem_nhdsWithin,Entry.widen.eventually
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hpos))] with ε he he'
    have hε : 0 < ε := he
    have hε' : 2*ε ≤ r := le_of_lt he'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1/ε))] with n hn
    rw [div_le_iff₀ hε] at hn
    apply add_le_add
    · exact s.monotone P J _ _ _ _ _ (fun z h =>
        le_trans h (mul_le_mul_of_nonneg_left (by linarith : ε ≤ 2*ε) (Nat.cast_nonneg _))) _ _ _ _
    refine sum_le_sum fun j hj' => ?_
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg s.hb.le _)
    refine s.monotone P J _ _ _ _ _ ?_ _ _ _ _
    intro z h
    have h1 := before_exit (x := z+j*r) (mem_range.mp hj').le hε' hn le_rfl h
    change -z ≤ j*(2*ε)
    linarith


end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation

/-- Prefix, terminal charge and age corrections need only be negligible in
log rate at each fixed capacity. The upper and lower tests can differ. -/
theorem compare_clocks {L U Z : Experiment} {b c : ℝ} (hz : Growing Z)
    (hu : ∀ a > c, EventuallyBelow U b a)
    (hl : ∀ a < c, EventuallyAbove L b a)
    (h : ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ (m : ℕ → ℕ) (u l : ℕ → ℝ), Clock m ∧ Cost u ∧ Cost l ∧
        ∀ᶠ n in atTop, l n * L B (ε/2) (m n) ≤ Z B ε n ∧
          Z B ε n ≤ u n * U B (2*ε) (m n)) :
    Estimates Z b c := by
  refine ⟨hz,?_,?_⟩
  · intro a ha
    obtain ⟨d,hd,hd'⟩ := exists_between ha
    filter_upwards [h, hu d hd, eventually_gt_atTop (0:ℝ)] with B hB hU hp
    filter_upwards [hB,widen.eventually hU] with ε hε he
    obtain ⟨m,u,l,hm,hc,_,hb⟩ := hε
    have hh : b+d/B^2 < b+a/B^2 := by gcongr
    filter_upwards [hb,hm.cofinal.eventually he,upper_price hm hc hh,hc.positive] with n hn hi h1 h2
    exact hn.2.trans ((mul_le_mul_of_nonneg_left hi h2.le).trans h1)
  intro a ha
  obtain ⟨d,hd,hd'⟩ := exists_between ha
  filter_upwards [h, hl d hd', eventually_gt_atTop (0:ℝ)] with B hB hL hp
  filter_upwards [hB,narrow.eventually hL] with ε hε he
  obtain ⟨m,u,l,hm,_,hc,hb⟩ := hε
  have hh : b+a/B^2 < b+d/B^2 := by gcongr
  filter_upwards [hb,hm.cofinal.eventually he,lower_price hm hc hh,hc.positive] with n hn hi h1 h2
  exact h1.trans ((mul_le_mul_of_nonneg_left hi h2.le).trans hn.1)

namespace Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (o : S) (J : S → A → ℝ) {reserve : ℝ}

theorem primary (fresh : Bool) (i : S) (hr : reserve ∈ Set.Icc (0:ℝ) 1)
    (hj : ∀ i a, J i a = 0 ∨ J i a = 1)
    (hm : ∃ i a, 0 < P.p i a ∧ J i a = 1) (Z : Experiment) (hz : Growing Z)
    (h : ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ (m : ℕ → ℕ) (u l : ℕ → ℝ), Clock m ∧ Cost u ∧ Cost l ∧
        ∀ᶠ n in atTop, l n * s.observed P o J i reserve fresh false
          (width true) B (ε/2) (m n) ≤ Z B ε n ∧
          Z B ε n ≤ u n * s.ceiling P o J i reserve fresh B (2*ε) (m n)) :
    Soft.costLimit Z (log s.R) (s.amount P.eigen.law o J fresh) := by
  have h1 := (compare_clocks hz (s.upper_exit P o J fresh i hr hj hm)
    (s.lower_window P o J fresh false true i hj hr) h).capacity
  rw [neg_neg] at h1
  have hh := s.compared P o J hj hm
  exact ⟨by cases fresh; exact hh.1.trans hh.2; exact hh.1, h1⟩

end Supply
end RenewableSelfRevision.Formation
