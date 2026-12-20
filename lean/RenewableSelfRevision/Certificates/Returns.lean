import RenewableSelfRevision.Certificates.Triangle

/-! Pair equal-mark return words. The mark may have either sign and
the second half uses the swapped return word including all its spills. -/
noncomputable section
namespace RenewableSelfRevision.Certificates
open Finset RenewableSelfRevision.Triangle
open scoped Classical

def loops (b m : ℕ) := (live b full m).filter (fun w => finish full w = full)
def dryLoops (b m : ℕ) := (clean b m).filter (fun w => finish full w = full)

def cell (b m k : ℕ) := (loops b m).filter (fun w => changes true w = k)
def pairs (b m : ℕ) := ((loops b m) ×ˢ (loops b m)).filter
  (fun p => changes true p.1 = changes true p.2)
def concat (p : List Act × List Act) := p.1 ++ p.2.map swap

theorem changes_le (w : List Act) : changes true w ≤ w.length := by
  induction w with
  | nil => simp [changes]
  | cons a w ih => cases a <;> simp [changes,change] at * <;> omega

theorem cell_range {b m : ℕ} {w : List Act} (h : w ∈ loops b m) :
    changes true w ∈ range (m+1) := by
  have hw := ((live_mem ..).mp (mem_filter.mp h).1).1
  exact mem_range.mpr (Nat.lt_succ_of_le ((changes_le w).trans_eq hw))

theorem pair_square (b m : ℕ) : (loops b m).card^2 ≤ (m+1)*(pairs b m).card := by
  have a : (loops b m).card = ∑ k ∈ range (m+1), (cell b m k).card :=
    card_eq_sum_card_fiberwise (f:=changes true) (fun _ hw => cell_range hw)
  have f : ∀ p ∈ pairs b m, changes true p.1 ∈ range (m+1) :=
    fun p h => cell_range (mem_product.mp (mem_filter.mp h).1).1
  have z : (pairs b m).card = ∑ k ∈ range (m+1), (cell b m k).card^2 := by
    rw [card_eq_sum_card_fiberwise (f:=fun p : List Act × List Act => changes true p.1)
        (t:=range (m+1)) (fun p h => f p h)]
    refine sum_congr rfl fun k _ => ?_
    have e : (pairs b m).filter (fun p => changes true p.1 = k) =
        (cell b m k) ×ˢ (cell b m k) := by
      ext ⟨u,v⟩
      simp only [pairs,cell,mem_filter,mem_product]
      constructor
      · rintro ⟨⟨⟨hu,hv⟩,h⟩,r⟩
        exact ⟨⟨hu,r⟩,hv,h.symm.trans r⟩
      · rintro ⟨⟨hu,r⟩,hv,h⟩
        exact ⟨⟨⟨hu,hv⟩,r.trans h.symm⟩,r⟩
    rw [e,card_product,sq]
  rw [a,z]
  simpa using sum_mul_sq_le_sq_mul_sq (R:=ℕ) (range (m+1)) (fun _ => 1)
    (fun k => (cell b m k).card)

theorem pair_injection {b m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (pairs b m).card ≤ (band b true (m+m) x).card := by
  apply card_le_card_of_injOn concat
  · rintro ⟨u,v⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    obtain ⟨hu,ret⟩ := mem_filter.mp hu
    obtain ⟨lu,su⟩ := (live_mem ..).mp hu
    obtain ⟨lv,sv⟩ := (live_mem ..).mp (mem_filter.mp hv).1
    have hh : sumH true u = sumH true v := by rw [center_changes,center_changes,lu,lv,he]
    obtain ⟨hs,hz⟩ := join_equal_current su sv ret hh
    exact mem_filter.mpr ⟨(live_mem ..).mpr ⟨by simp [concat,lu,lv],hs⟩,
      by simpa [concat,hz] using hx⟩
  · rintro ⟨u,v⟩ h ⟨r,s⟩ j eq
    have same : u.length = r.length :=
      (((live_mem ..).mp (mem_filter.mp (mem_product.mp (mem_filter.mp h).1).1).1).1).trans
      (((live_mem ..).mp (mem_filter.mp (mem_product.mp (mem_filter.mp j).1).1).1).1).symm
    change u ++ v.map swap = r ++ s.map swap at eq
    have hs := List.append_inj_right eq same
    exact Prod.ext (List.append_inj_left eq same)
      (by simpa [List.map_map,Function.comp_def] using congrArg (List.map swap) hs)

theorem mass_pair {b m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    mass (loops b m) m ^ 2 / ((m:ℝ)+1) ≤ mass (band b true (m+m) x) (m+m) := by
  have h := le_trans (pair_square b m)
    (Nat.mul_le_mul_left _ (pair_injection (b:=b) (m:=m) hx))
  unfold mass
  rw [div_pow,pow_add, ← sq]
  field_simp
  exact_mod_cast h

theorem point_count (T : Finset (List Act)) :
    (∑ w ∈ T, point full (finish full w)) =
       (((T.filter (fun w => finish full w = full)).card):ℝ) := by
  let p := fun w => finish full w = full
  calc
    _ = ∑ w ∈ T, if p w then (1:ℝ) else 0 := by
      exact sum_congr rfl fun w _ => by
        by_cases h : finish full w = full
        · simp [point,p,h]
        · simp [point,p,h,Ne.symm h]
    _ = _ := sum_boole p T

theorem full_volume (b m : ℕ) :
    volume b 1 (point full) full m = ((loops b m).card:ℝ) := by
  rw [unit_volume]
  exact point_count _

theorem dry_volume (b m : ℕ) :
    volume b 0 (point full) full m = ((dryLoops b m).card:ℝ) := by
  rw [clean_volume]
  exact point_count _

theorem dry_band (b t : ℕ) {x : ℝ} (hx : 0 ≤ x) : dryLoops b t ⊆ band b false t x := by
  intro w hw
  obtain ⟨hc,ret⟩ := mem_filter.mp hw
  obtain ⟨hl,dry⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨hl,?_⟩
  change |(sumH false w:ℝ)| ≤ x
  simp [signed_balance full w,ret,dry,hx]

theorem mono_mass {A B : Finset (List Act)} (h : A ⊆ B) (t : ℕ) : mass A t ≤ mass B t :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

theorem lower_A {b : ℕ} (C : Cert b 0) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    C.B * C.l^(m+m) ≤ mass (band b false (m+m) x) (m+m) := by
  have h := C.return_volume (le_refl 0) m
  rw [dry_volume] at h
  exact h.trans (mono_mass (dry_band b _ hx) _)

theorem lower_B {b : ℕ} (C : Cert b 1) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    C.B^2 * C.l^((k+k)+(k+k)) / (((k+k:ℕ):ℝ)+1) ≤
      mass (band b true ((k+k)+(k+k)) x) ((k+k)+(k+k)) := by
  have h := C.return_volume zero_le_one k
  rw [full_volume] at h
  have pos := mul_nonneg C.Bpos.le (pow_nonneg C.l_pos.le (k+k))
  refine le_trans ?_ (mass_pair (b:=b) (m:=k+k) hx)
  rw [pow_add C.l (k+k) (k+k), ← sq, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ pos h 2) (by positivity)

theorem upper_B {b : ℕ} (C : Cert b 1) (x : ℝ) (t : ℕ) :
    mass (band b true t x) t ≤ C.A * C.u^t := by
  have h := C.total_volume zero_le_one t
  rw [unit_volume] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact (mono_mass (band_live ..) _).trans h

end RenewableSelfRevision.Certificates
