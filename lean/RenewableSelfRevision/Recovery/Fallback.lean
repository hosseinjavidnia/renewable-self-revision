import RenewableSelfRevision.Recovery.Funding
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Fallback

/- On a true stay the rear may be ready even when the strobe is low.
Use one potential set of post-strobe clocks, sampled after deciding
whether the incumbent is displaced. -/
variable {N D q k u y a b r c : ℝ}

theorem displaced (hp : 1/2 ≤ p) (hd : 0 < D)
    (hu : D ≤ p+(1-p)*0.000001) (hv : p*(race 0.00045-0.000003) ≤ N)
    (hs : 0.99 ≤ r) (ha : N/D*r ≤ q) :
    0.00030 * 0.99 ≤ q := by
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right Contact.low.1.le 0.000003)
    (show 0 ≤ p by linarith)
  have hn := (Hardware.Trial.low_report hp hd hu (hh.trans hv)).1
  exact (mul_le_mul hn.le hs (by norm_num) (by linarith)).trans ha

theorem service (hk : 0.995 ≤ k) (hc : 0.999 ≤ c) :
    0.80 < k*c*(race 50*race 5) ∧ race 50*race 3 < 0.737 := by
  have hh := mul_le_mul hk hc (by norm_num) (by linarith)
  exact ⟨by linarith [mul_le_mul hh paired.1.le (by norm_num) (by linarith)],paired.2.2.1⟩

/- Capped paid coupling on a finite sample space. good = true stay
without any fresh switch. Retained service has the same next observable
on joint closure. On moved paths only the wrong tip can serve a pulse. -/
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
variable {Ω S A : Type*} [Fintype Ω] [Fintype S]
def mass (m : Ω → ℝ) (P : Ω → Prop) := ∑ x, if P x then m x else 0
def row (m : Ω → ℝ) (x : Ω → Option S) (i : S) :=
  ∑ w, if x w = some i then m w else 0

theorem total (m : Ω → ℝ) (x : Ω → Option S) :
    ∑ i, row m x i = mass m (fun w => x w ≠ none) := by
  unfold row mass
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => by cases h : x w <;>simp [h]

theorem coupled (R : Decision S A) (s : S) (a : A)
    (m : Ω → ℝ) (hm : ∀ w, 0 ≤ m w)
    (stay moved : Ω → Prop) (keep pulse : Ω → Option S)
    (hk : R.next s (R.choice s) = row m keep) (hp : R.next s a = row m pulse)
    (same : ∀ w, stay w → ¬moved w → pulse w ≠ none → pulse w = keep w)
    (hbad : mass m (fun w => ¬stay w) ≤ 0.000004)
    (hq : 0.00030 * 0.99 ≤ mass m (fun w => stay w ∧ moved w))
    (hw : mass m (fun w => stay w ∧ moved w ∧ pulse w ≠ none) ≤
      mass m (fun w => stay w ∧ moved w)*0.001)
    (hg : mass m (fun w => stay w ∧ moved w)*0.80 - 0.00001 ≤
      mass m (fun w => stay w ∧ moved w ∧ keep w ≠ none)) :
    R.Pulse s a := by
  let common : Ω → Option S := fun w => if stay w ∧ ¬moved w then pulse w else none
  have hh (w : Ω) (i : S) (h : common w = some i) : pulse w = some i ∧ keep w = some i := by
    unfold common at h
    split at h
    · rename_i h₀
      exact ⟨h,(same _ h₀.1 h₀.2 (by simp [h])).symm.trans h⟩
    contradiction
  have sub (x : Ω → Option S) (h : ∀ w i, common w = some i → x w = some i) (i : S) :
      row m common i ≤ row m x i := by
    apply Finset.sum_le_sum
    intro w _
    by_cases hw : common w = some i
    · simp [hw,h w i hw]
    simp only [hw,if_false]
    split <;> simp [hm w]
  refine ⟨row m common,_,hp.symm ▸ sub pulse (fun w i e => (hh _ _ e).1),
    hk.symm ▸ sub keep (fun w i e => (hh _ _ e).2),hq,?_,?_⟩
  · simp only [leaf,Pi.one_apply,mul_one,hp,total]
    refine le_trans ?_ (add_le_add hw hbad)
    simp only [mass,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    by_cases hs : stay w <;> by_cases he : moved w <;>
      by_cases hj : pulse w = none <;> simp [common,hs,he,hj,hm w]
  simp only [truthful,leaf,Pi.one_apply,mul_one,hk,total]
  refine hg.trans ?_
  simp only [mass,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro w _
  by_cases hs : stay w
  · by_cases he : moved w
    · by_cases hj : keep w = none <;>simp [common,hs,he,hj]
    by_cases hj : pulse w = none
    · simp [common,hs,he,hj];split <;>simp [hm w]
    simp [common,hs,he,hj,←same w hs he hj]
  simp [common,hs];split <;>simp [hm w]

end Fallback
end RenewableSelfRevision.Recovery
