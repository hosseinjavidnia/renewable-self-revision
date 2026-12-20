import Mathlib.Algebra.GCDMonoid.Finset
import RenewableSelfRevision.Entry.Insert
import RenewableSelfRevision.Entry.Entropy

/-! The period modulus is used only for one short filler cycle.
Every other inserted length is taken a multiple of that modulus. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph
open scoped Topology Classical
variable {S E : Type*}

def Divisible (S : Type*) [Fintype S] (M : ℕ) :=
  0 < M ∧ ∀ d : ℕ, 0 < d → d ≤ Fintype.card S → d ∣ M

def modulus (N : ℕ) := ((range (N+1)).erase 0).lcm id

theorem modulus_dvd [Fintype S] {N : ℕ} (h : Fintype.card S ≤ N) :
    Divisible S (modulus N) := by
  constructor
  · exact Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun x hx => (mem_erase.mp hx).1))
  · intro d hd h'
    exact Finset.dvd_lcm (f := id) (mem_erase.mpr
      ⟨hd.ne',mem_range.mpr (Nat.lt_succ_of_le (h'.trans h))⟩)

namespace Graph
variable {G : Graph S E} {i j : S} {w : List E}

theorem walk.shorten (h : G.walk i j w) (a b : ℕ) (hab : a < b) (hb : b < w.length)
    (he : G.last i (w.take a) = G.last i (w.take b)) :
    ∃ v, G.walk i j v ∧ 0 < v.length ∧ v.length < w.length := by
  have hh (k : ℕ) : G.walk i j (w.take k ++ w.drop k) := by
    rwa [List.take_append_drop]
  have h1 := (hh a).split.1
  rw [he] at h1
  refine ⟨_,h1.join (hh b).split.2,?_⟩
  rw [List.length_append,List.length_take,List.length_drop]
  omega

variable [Fintype S]

theorem short_walk (h : ∃ w, G.walk i j w ∧ 0 < w.length) :
    ∃ v, G.walk i j v ∧ 0 < v.length ∧ v.length ≤ Fintype.card S := by
  have h0 : ∃ n : ℕ, ∃ w, G.walk i j w ∧ 0 < w.length ∧ w.length = n := by
    obtain ⟨v,hv,hp⟩ := h
    exact ⟨_,v,hv,hp,rfl⟩
  obtain ⟨w,hw,hp,hn⟩ := Nat.find_spec h0
  let f : Fin w.length → S := fun k => G.last i (w.take k)
  have he (a b : Fin w.length) (hab : a < b) (hh : f a = f b) : False := by
    obtain ⟨v,hv,h',hv'⟩ := hw.shorten a b hab b.isLt hh
    exact (Nat.find_min h0 (hv'.trans_eq hn)) ⟨v,hv,h',rfl⟩
  have hi : Function.Injective f := by
    intro a b hh
    exact le_antisymm (le_of_not_gt fun h => he b a h hh.symm)
      (le_of_not_gt fun h => he a b h hh)
  exact ⟨w,hw,hp,by simpa using Fintype.card_le_of_injective _ hi⟩

theorem reaches.short (h : G.reaches i j) :
    ∃ w, G.walk i j w ∧ w.length ≤ Fintype.card S := by
  obtain ⟨v,hv⟩ := h
  rcases Nat.eq_zero_or_pos v.length with hz|hp
  · exact ⟨v,hv,hz.le.trans (Nat.zero_le _)⟩
  obtain ⟨w,hw,_,hh⟩ := short_walk ⟨v,hv,hp⟩
  exact ⟨w,hw,hh⟩

variable [Fintype E] {x : E → ℝ} {M : ℕ}

theorem filler (h : G.Flow x) (hm : Divisible S M) (hw : G.walk i j w)
    (hv : ∀ e, 0 < x e → G.visits i w (G.src e)) :
    ∃ d : ℕ, 0 < d ∧ d ∣ M ∧ ∃ c : ℝ, (Family.single hw).Adds d 0 c := by
  obtain ⟨e,_,he⟩ := (sum_pos_iff_of_nonneg fun e _ => h.simplex.1 e).mp
    (h.simplex.2.symm ▸ zero_lt_one)
  obtain ⟨k,hk,h1,h2⟩ := hv e he
  let z := G.last i (w.take k)
  have hp : ∃ v, G.walk z z v ∧ 0 < v.length := by
    obtain ⟨a,ha⟩ := h1
    obtain ⟨b,hb⟩ := (G.return_edge x h e he).trans h2
    have hc : G.walk (G.src e) (G.dst e) [e] := ⟨⟨rfl,trivial⟩,rfl⟩
    exact ⟨_,(ha.join hc).join hb,by simp⟩
  obtain ⟨v,hv',hp',hb'⟩ := short_walk hp
  exact ⟨v.length,hp',hm.2 v.length hp' hb',_,(Family.single hw).anchored
    (Family.single hv') (Family.single_seen hw hk) (Family.single hv').zero le_rfl⟩

theorem returns_on_support (h : G.Flow x) (hw : G.valid i w)
    (hp : ∀ e ∈ w, 0 < x e) : G.reaches (G.last i w) i := by
  induction w generalizing i with
  | nil => exact reaches.refl G i
  | cons e v ih =>
    rw [valid] at hw
    rw [last,← hw.1]
    exact (ih hw.2 (List.forall_mem_cons.mp hp).2).trans
      (G.return_edge x h e (List.forall_mem_cons.mp hp).1)

end Graph
end RenewableSelfRevision.Entry
