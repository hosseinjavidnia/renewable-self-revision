import RenewableSelfRevision.Triangle.Estimates
import Mathlib.Data.Int.Interval

/-!
For the second mark we avoid assumptions about an invariant law. Concatenate
two arbitrary equal-current paths, exchanging the stores on the second path.
Between them, two deposits per unit of capacity give a legal return to full.
Their marks cancel even if one of the deposits spills.
-/
noncomputable section
namespace RenewableSelfRevision.Triangle
open Finset Act
open scoped Classical

def pad : ℕ → List Act
  | 0 => []
  | n+1 => addL :: addR :: pad n

theorem pad_properties (b : ℕ) :
    (pad b).length = 2*b ∧ sumH true (pad b) = 0 ∧
    ∀ s, Valid b s → survives b s (pad b) ∧ finish s (pad b) = full := by
  have monotone (w : List Act) (c : ℕ) (s : State) (h : survives c s w) :
      survives (c+1) s w := by
    induction w generalizing s with
    | nil => exact Nat.le_succ_of_le h
    | cons a w ih => exact ⟨Nat.le_succ_of_le h.1, ih _ h.2⟩
  induction b with
  | zero =>
    simp only [pad, List.length_nil, mul_zero, sumH, List.map_nil, List.sum_nil,
      survives, finish, true_and]
    rintro ⟨x,y⟩ h
    simp [Valid] at h
    simp [full,h,Valid]
  | succ b ih =>
    refine ⟨?_,?_,?_⟩
    · simp [pad,ih.1]; omega
    · simp [pad,mark,ih.2.1]
    · rintro ⟨x,y⟩ h
      change x+y ≤ b+1 at h
      have hv : Valid b (x-1,y-1) := by change x-1+(y-1) ≤ b; omega
      obtain ⟨hw,he⟩ := ih.2.2 _ hv
      exact ⟨⟨h,by change x-1+y ≤ b+1; omega,monotone _ _ _ hw⟩,he⟩

theorem current_range (w : List Act) :
    sumH true w ∈ Icc (-(w.length:ℤ)) (w.length:ℤ) := by
  simp only [mem_Icc]
  induction w with
  | nil => simp [sumH]
  | cons a w ih => cases a <;> simp only [sumH_cons, mark, if_true, List.length_cons] <;> omega

theorem popular (b m : ℕ) :
    ∃ S : Finset (List Act), (live b full m).card ≤ (2*m+1)*S.card ∧
    S ⊆ live b full m ∧ ∀ u ∈ S, ∀ v ∈ S, sumH true u = sumH true v := by
  let I := Icc (-(m:ℤ)) (m:ℤ)
  let cell := fun z : ℤ => (live b full m).filter (fun w => sumH true w = z)
  have ne : I.Nonempty := ⟨0,mem_Icc.mpr (by omega)⟩
  obtain ⟨z,_,hz⟩ := exists_max_image I (fun i => (cell i).card) ne
  have hc : I.card = 2*m+1 := by unfold I; rw [Int.card_Icc]; omega
  have hf : Set.MapsTo (sumH true) (live b full m) I := by
    intro w hw
    have e := ((live_mem ..).mp hw).1
    simpa only [I,mem_coe,e] using current_range w
  refine ⟨cell z,?_,filter_subset _ _,fun _ hu _ hv =>
    (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩
  rw [card_eq_sum_card_fiberwise hf,← hc]
  exact (sum_le_card_nsmul I _ _ hz).trans_eq (smul_eq_mul ..)

def extra (p : ℕ) := List.replicate p addL

theorem extra_ok (b p : ℕ) (hp : p ≤ 1) (s : State) (hs : Valid b s) :
    survives b s (extra p) ∧ |(sumH true (extra p):ℝ)| ≤ 1 := by
  have : p = 0 ∨ p = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨hs, by simp [extra,sumH]⟩
  · refine ⟨⟨hs,?_⟩, by norm_num [extra,sumH,mark]⟩
    change s.1-1+s.2 ≤ b
    unfold Valid at hs
    omega

def link (b p : ℕ) (x : List Act × List Act) :=
  x.1 ++ (pad b ++ (x.2.map swap ++ extra p))

theorem link_good {b p m : ℕ} (hp : p ≤ 1) {u v : List Act}
    (hu : u ∈ live b full m) (hv : v ∈ live b full m)
    (he : sumH true u = sumH true v) {x : ℝ} (hx : 1 ≤ x) :
    link b p (u,v) ∈ band b true (2*m+2*b+p) x := by
  obtain ⟨lu,su⟩ := (live_mem ..).mp hu
  obtain ⟨lv,sv⟩ := (live_mem ..).mp hv
  obtain ⟨lp,hp0,ret⟩ := pad_properties b
  obtain ⟨sp,ep⟩ := ret _ (terminal_valid su)
  have ss : survives b full (v.map swap) := (swap_live b full v).mpr sv
  obtain ⟨se,me⟩ := extra_ok b p hp _ (terminal_valid ss)
  simp only [band,mem_filter,live_mem,link]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [lp,lu,lv,extra]; omega
  · rw [survives_append,survives_append,ep,survives_append]
    exact ⟨su,sp,ss,se⟩
  · simp only [sumH_append,hp0,swap_total,he,zero_add,add_neg_cancel_left]
    exact me.trans hx

theorem pair_count {b p m : ℕ} (hp : p ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    (live b full m).card ^ 2 ≤
    (2*m+1)^2 * (band b true (2*m+2*b+p) x).card := by
  obtain ⟨S,hc,hs,eq⟩ := popular b m
  have inj : Set.InjOn (link b p) (S ×ˢ S : Finset _) := by
    rintro ⟨u,v⟩ huv ⟨r,t⟩ hrt e
    have hlen : u.length = r.length :=
      ((live_mem ..).mp (hs (mem_product.mp huv).1)).1.trans
      ((live_mem ..).mp (hs (mem_product.mp hrt).1)).1.symm
    change u ++ (pad b ++ (v.map swap ++ extra p)) =
           r ++ (pad b ++ (t.map swap ++ extra p)) at e
    have l := List.append_inj_left e hlen
    have rt := List.append_inj_right e hlen
    have hmap : v.map swap = t.map swap := List.append_cancel_right (List.append_cancel_left rt)
    have hvt : v = t := by
      simpa [List.map_map,Function.comp_def] using congrArg (List.map swap) hmap
    exact Prod.ext l hvt
  have sub : Set.MapsTo (link b p) (S ×ˢ S : Finset _) (band b true (2*m+2*b+p) x) := by
    rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    exact link_good hp (hs hu) (hs hv) (eq u hu v hv) hx
  have h := card_le_card_of_injOn _ sub inj
  rw [card_product, ← sq] at h
  refine le_trans (Nat.pow_le_pow_left hc 2) ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ h

end RenewableSelfRevision.Triangle
