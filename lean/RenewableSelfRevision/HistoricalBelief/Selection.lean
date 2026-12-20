import RenewableSelfRevision.HistoricalBelief.Cells

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Conflict
open Finset Real
open scoped Classical
variable {H Q M : Type*} [Fintype H] [Fintype Q]
    (s : H → Q → Bool → ℝ) (w : H → Q → ℝ)

def pay (pick : H → Q → Bool) := ∑ x,∑ q,w x q*s x q (pick x q)

theorem calibrated (pick : H → Q → Bool) (fit : H → Q → Bool → ℝ)
    (hw : ∀ x q,0 ≤ w x q) (hl : (∑ x,∑ q,w x q)=1) {ε : ℝ}
    (he : ∀ x q a,|fit x q a-s x q a| ≤ ε)
    (hp : ∀ x q a,fit x q a ≤ fit x q (pick x q)) :
    star s w - 2*ε ≤ pay s w pick := by
  calc
    _ = ∑ x, ∑ q,w x q * (better s x q-2*ε) := by
      simp only [star,mul_sub,sum_sub_distrib,←sum_mul,hl,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (hw _ _)
      have hr := Predictor.regret (he x q) (hp x q)
      unfold better
      exact sub_le_iff_le_add.mpr (max_le (sub_le_iff_le_add.mp (hr false))
        (sub_le_iff_le_add.mp (hr true)))

theorem window {r t β ε κ : ℝ} (h : star s w - 2*ε-κ ≤ t)
    (ha : r ≤ star s w - β) (hb : 2*ε+κ < β) : r < t := by linarith

theorem deadline {w r t δ : ℝ} (hw : 0 < w) (hu : w < 1) (hr : 0 < r) (ht : r < t)
    (hd : 0 < δ) (hf : δ < 1) (n : ℕ) :
    1-δ ≤ w*t^n/(w*t^n+(1-w)*r^n) ↔
      ⌈log ((1-w)*(1-δ)/(w*δ))/log (t/r)⌉₊ ≤ n := by
  have hh : 0 < t := hr.trans ht
  have hp := sub_pos.mpr hu
  have hq := sub_pos.mpr hf
  have hb : 0 < log (t/r) := log_pos ((one_lt_div hr).mpr ht)
  rw [Nat.ceil_le,div_le_iff₀ hb,←log_pow,log_le_log_iff (by positivity) (by positivity),
    div_pow,div_le_div_iff₀ (by positivity) (by positivity),le_div_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

theorem noResident {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (n : ℕ) :
    w*t^(n+1)/(w*t^(n+1)+(1-w)*0^(n+1))=1 := by
  simp [hw.ne',ht.ne']

theorem allFormed {r t : ℝ} (ht : 0 < t) (n : ℕ) :
    1*t^n/(1*t^n+(1-1)*r^n)=1 := by simp [ht.ne']

end RenewableSelfRevision.HistoricalBelief.Conflict

namespace RenewableSelfRevision.HistoricalBelief.Lottery
open Conflict Set
open scoped Classical
variable {H Q M : Type*} (p : H → Q → ℝ) (R : Set ℚ)

def game (h : H) (q : Q × R) (a : Bool) : ℝ := if a then p h q.1 else q.2.val

def separates := ∀ x y q,p x q < p y q → ∃ r ∈ R,p x q < r ∧ (r:ℝ) < p y q

theorem exact (hs : separates p R) (c : H → M) :
    colors (game p R) c ↔ ∀ x y,c x=c y → p x=p y := by
  constructor
  · intro h
    have hl (x y : H) (he : c x=c y) (q : Q) : p x q ≤ p y q := by
      by_contra! hh
      obtain ⟨r,hr,h1,h2⟩ := hs _ _ _ hh
      exact h x y he (q,⟨r,hr⟩) ⟨h2,h1⟩
    exact fun x y he => funext fun q => le_antisymm (hl _ _ he q) (hl _ _ he.symm q)
  intro h x y he q
  simp [opposed,game,h x y he]
  exact fun hh => hh.le

theorem finite [Finite H] [Finite Q] : ∃ T : Set ℚ,T.Finite ∧ separates p T := by
  let G := {z : H × H × Q | p z.1 z.2.2 < p z.2.1 z.2.2}
  choose r hr using (fun z : G => exists_rat_btwn (show p z.val.1 z.val.2.2 < p z.val.2.1 z.val.2.2 from z.property))
  refine ⟨range r,finite_range r,fun x y q h => ?_⟩
  let z : G := ⟨(x,y,q),h⟩
  exact ⟨r z,mem_range_self z,hr z⟩

theorem complete (hs : separates p R) (c : H → M)
    (h : colors (game p R) c) : ∃ d : M → Q → ℝ,∀ x,d (c x) = p x := by
  have he := (exact p R hs c).mp h
  let d := fun m => if h : ∃ y,c y=m then p h.choose else 0
  refine ⟨d,fun x => ?_⟩
  have hh : ∃ y,c y=c x := ⟨x,rfl⟩
  simp only [d,dif_pos hh]
  exact he _ _ hh.choose_spec

end RenewableSelfRevision.HistoricalBelief.Lottery
