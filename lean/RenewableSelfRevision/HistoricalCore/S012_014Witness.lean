import RenewableSelfRevision.HistoricalCore.S012_012_014

/-! S12.14. The anchor is present by construction. The remaining set
is any subset of the two catalytic sites. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Atlas
open Set Real
open scoped Classical

def signal := 1 - exp (-(1/100))
theorem signal_bounds : 1/200 < signal ∧ signal < 1/50 := by
  have h := add_one_le_exp (1/100)
  have he : exp (-(1/100)) ≤ 100/101 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith
  unfold signal
  constructor <;> linarith [add_one_le_exp (-(1/100))]

def clamp (A : Set Bool) (x : Bool) :=
  if ∃ y ∈ A, y ≠ x then signal else 0

def choices (ε : ℝ) :=
  {A : Set Bool | (1/200:ℝ) ≤ (if A.Nonempty then signal else 0) ∧
   ∀ x, |clamp A x - clamp univ x| ≤ ε}

theorem intact (x : Bool) : clamp univ x = signal := by
  exact if_pos ⟨!x,mem_univ _,by cases x <;> decide⟩

theorem someSite {ε : ℝ} {A : Set Bool} (h : A ∈ choices ε) : A.Nonempty := by
  by_contra hn
  have he := h.1
  rw [if_neg hn] at he
  norm_num at he

theorem coarse : minima (choices (1/50)) = {A | ∃ b : Bool, A = {b}} := by
  have hpass (A : Set Bool) (ha : A.Nonempty) : A ∈ choices (1/50) := by
    refine ⟨by rw [if_pos ha]; exact signal_bounds.1.le,fun x => ?_⟩
    rw [intact,clamp]
    split
    · norm_num
    · rw [zero_sub,abs_neg,abs_of_pos (by linarith [signal_bounds.1] : 0 < signal)]
      exact signal_bounds.2.le
  ext A
  constructor
  · intro hm
    obtain ⟨x,hx⟩ := someSite hm.1
    exact ⟨x,(Minimal.eq_of_le hm (hpass {x} (singleton_nonempty _))
      (singleton_subset_iff.mpr hx)).symm⟩
  rintro ⟨x,rfl⟩
  refine ⟨hpass _ (singleton_nonempty _),fun B hb hs => ?_⟩
  obtain ⟨y,hy⟩ := someSite hb
  have he : y = x := hs hy
  subst y
  exact singleton_subset_iff.mpr hy

theorem fine {ε : ℝ} (h0 : 0 ≤ ε) (h : ε < signal) : choices ε = {univ} := by
  ext A
  constructor
  · intro ha
    apply Set.eq_univ_of_forall
    intro b
    by_contra hb
    have H := ha.2 (!b)
    have h' : ¬∃ y ∈ A, y ≠ (!b) := by
      rintro ⟨y,hy,hneq⟩
      have : y = b := by cases b <;> cases y <;> simp_all
      exact hb (this ▸ hy)
    rw [intact,clamp,if_neg h',zero_sub,abs_neg] at H
    exact h.not_ge ((le_abs_self _).trans H)
  rintro (rfl : A = univ)
  exact ⟨by rw [if_pos univ_nonempty]; exact signal_bounds.1.le,fun _ => by simpa⟩

end RenewableSelfRevision.HistoricalCore.Atlas
