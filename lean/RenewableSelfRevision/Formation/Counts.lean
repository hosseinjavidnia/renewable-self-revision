import RenewableSelfRevision.Formation.Prefix

open RenewableSelfRevision.Perron RenewableSelfRevision.Markov RenewableSelfRevision.Markov.Law RenewableSelfRevision.Reserve Finset Real Filter Topology
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (o : S) (J : S → A → ℝ) {reserve : ℝ}

theorem threshold_value (fresh : Bool) (hj : ∀ i a, J i a = 0 ∨ J i a = 1) :
    Joint.threshold (s.law P) o (s.driver P.eigen.law o J fresh) bill read
      (Service.box Unit) = -s.amount P.eigen.law o J fresh := by
  have he := Multiplier.scalar_cost (s.law P) o (s.driver P.eigen.law o J fresh) bill read
    (Multiplier.variance_positive _ _ _ _ _ (s.debits P o J fresh) (s.circuit P))
  rw [← s.amount_eq P.eigen.law o J _ hj,← he,Joint.cost,neg_neg]

theorem lower_window (fresh free two : Bool) (i : S)
    (hj : ∀ i a, J i a = 0 ∨ J i a = 1)
    (hr : reserve ∈ Set.Icc (0:ℝ) 1) (a : ℝ) (ha : a < -s.amount P.eigen.law o J fresh) :
    Entry.EventuallyAbove (s.observed P o J i reserve fresh free (width two)) (log s.R) a := by
  have hh : Joint.Gauge (width true) 1 :=
    ⟨one_pos,fun _ => by simp [width],fun _ => by simp [width]⟩
  have h := Joint.bounds (s.law P) o (s.driver P.eigen.law o J fresh) read
    (s.raw P) id (event J fresh) 0 (s.rate P.eigen.law o J fresh) (s.hard P) (width true)
    (fun _ : Empty => ordered ()) ordered bill (Service.box Unit)
    (s.lift P o J fresh) (s.centered P.eigen.law o J fresh) (fun j => nomatch j)
    (s.debits P o J fresh) Service.box_geometry hh (s.readiness P)
  rw [s.base,s.threshold_value _ _ _ _ hj] at h
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have h1 := (s.priming P o J hr fresh free true i).above (h.lower b hb') hb
  filter_upwards [h1] with B hB
  filter_upwards [hB] with ε he
  filter_upwards [he] with n hn
  apply hn.trans
  refine s.monotone P J _ _ _ _ _ ?_ _ _ _ _
  intro z hz
  change width true z ≤ _ at hz
  cases two
  · exact (neg_le_abs _).trans hz
  exact hz

theorem upper_window (fresh free two : Bool) (i : S)
    (hj : ∀ i a, J i a = 0 ∨ J i a = 1)
    (hm : ∃ i a, 0 < P.p i a ∧ J i a = 1)
    (hr : 0 ≤ reserve) (a : ℝ) (ha : -s.amount P.eigen.law o J fresh < a) :
    Entry.EventuallyBelow (s.observed P o J i reserve fresh free (width two)) (log s.R) a := by
  have hμ : 0 < Sensitivity.mean J o P.eigen.law := by
    obtain ⟨i,a,hp,hj'⟩ := hm
    exact (marked P.eigen.law o J hj ⟨i,a,(P.eigen.q_pos i a).mpr hp,hj'⟩).1
  have hcross : 0 ≤ Joint.covariance (s.law P) o (s.driver P.eigen.law o J fresh) read (bill ()) := by
    unfold law
    rw [s.use_cov]
    split
    · exact le_rfl
    exact (mul_pos (mul_pos s.dpos (sub_pos.mpr s.d_range.2)) hμ).le
  rw [← s.threshold_value _ _ _ fresh hj] at ha
  obtain ⟨z,hz,hz'⟩ := Multiplier.one_sided (s.law P) o (s.driver P.eigen.law o J fresh)
    bill read (Multiplier.variance_positive _ _ _ _ _ (s.debits P o J fresh) (s.circuit P))
    hcross (neg_lt_neg ha)
  have he := Soft.upper o (s.fits P o J i hr fresh free (width false))
    (s.centered P.eigen.law o J fresh) Service.box_geometry s.pivot_range.1.le
    s.pivot_range.2 (s.readiness P).vanish (s.readiness P).nonneg
    (Soft.minimum_window le_rfl) z (Soft.minimum_window (by simpa using hz))
    (neg_lt_neg_iff.mp hz')
  unfold reference at he
  rw [s.base] at he
  filter_upwards [he] with B hB
  filter_upwards [hB] with ε hε
  filter_upwards [hε] with n hn
  apply le_trans _ hn
  refine s.monotone P J _ _ _ _ _ ?_ _ _ _ _
  intro y hy
  change width two y ≤ _ at hy
  cases two
  · exact hy
  exact (neg_le_abs _).trans hy

end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (o : S) (J : S → A → ℝ) {reserve : ℝ}

theorem estimates (fresh free two : Bool) (i : S)
    (hj : ∀ i a, J i a = 0 ∨ J i a = 1)
    (hm : ∃ i a, 0 < P.p i a ∧ J i a = 1)
    (hr : reserve ∈ Set.Icc (0:ℝ) 1) :
    Entry.Estimates (s.observed P o J i reserve fresh free (width two)) (log s.R)
      (-s.amount P.eigen.law o J fresh) :=
  ⟨s.growing P o J i _ _ _ _,s.upper_window P o J fresh free two i hj hm hr.1,
    s.lower_window P o J fresh free two i hj hr⟩

theorem compared (hj : ∀ i a, J i a = 0 ∨ J i a = 1)
    (hm : ∃ i a, 0 < P.p i a ∧ J i a = 1) :
    0 < s.amount P.eigen.law o J true ∧
    s.amount P.eigen.law o J true < s.amount P.eigen.law o J false := by
  obtain ⟨i,a,hp,ha⟩ := hm
  exact s.ordering P.eigen.law o J hj ⟨i,a,(P.eigen.q_pos i a).mpr hp,ha⟩

/-- Raw physical draw probabilities, two measured currents and the two
ordered loss limits, including either enforcement of the extra packet or
its removal. Both free timing and compulsory greedy timing are covered. -/
theorem two_counts (root : P.eigen.root = s.v) (hq : s.q = s.d)
    (hj : ∀ i a, J i a = 0 ∨ J i a = 1)
    (hm : ∃ i a, 0 < P.p i a ∧ J i a = 1) :
    (∀ i a b, (s.raw P).p i (true,b,a) = s.u*(if b then s.q else 1-s.q)*P.p i a ∧
      (s.raw P).p i (false,b,a) = s.a*(if b then s.q else 1-s.q)*P.eigen.q i a) ∧
    s.rate P.eigen.law o J false = s.d * Sensitivity.mean J o P.eigen.law ∧
    s.rate P.eigen.law o J true = s.d^2 * Sensitivity.mean J o P.eigen.law ∧
    s.amount P.eigen.law o J true < s.amount P.eigen.law o J false ∧
    ∀ (i : S) (reserve : ℝ), reserve ∈ Set.Icc (0:ℝ) 1 →
      ∀ fresh free two : Bool, Soft.costLimit
        (s.observed P o J i reserve fresh free (width two)) (log s.R)
        (s.amount P.eigen.law o J fresh) := by
  have hh := s.compared P o J hj hm
  refine ⟨?_,by simp [rate],by simp [rate,pow_two],hh.2,?_⟩
  · intro i a b
    rw [hq]
    exact ⟨s.deployed P root _ _ _, s.passive P _ _ _⟩
  intro i reserve hr fresh free two
  have he := (s.estimates P o J fresh free two i hj hm hr).capacity
  rw [neg_neg] at he
  exact ⟨by cases fresh; exact hh.1.trans hh.2; exact hh.1,he⟩

end RenewableSelfRevision.Formation.Supply
