import RenewableSelfRevision.NonlinearBlock.PartError

/-! No assumption of trajectory convergence is needed for fixed
finite payment words. Each list must bill its actual total and have
a single unit of physical time. Every internal stock is observed. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

namespace Parts
open Markov.Law

variable (U : S → A → Items κ) (b : (κ → ℝ) → (κ → ℝ))

theorem tracks_ordered (ht : ∀ i j, ticks (U i j) = 1) (he : ∀ i j, total (U i j) = X (Y i j)) :
    Tracks Q o Y X (ordered U b) b := by
  intro T hT d hd
  obtain ⟨C,hC,h⟩ := approximation Q Y X U ht he
  obtain ⟨D,hD,hp⟩ := physical_tracked Q o Y X
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_id.const_div_atTop (C+D)).eventually_lt_const hd] with B hB hL i w hw x hx
  have hb : 0 < B := one_pos.trans_le hB
  have hL' : C/B+D/B ≤ d := by rw [← add_div]; exact hL.le
  have hL'' := (le_add_of_nonneg_left (div_nonneg hC.le hb.le)).trans hL'
  let v := flatten Q U i w
  have hv : ticks v = horizon T B := (length Q U ht i w).trans hw
  let k := fun j => ticks (v.take j)
  let t := fun j => clock hT.le B (k j)
  let z := fun j => B⁻¹ • total (v.take j)
  let y := fun j => (v.take j).foldl (applyPart b B) x
  have hclock (j : ℕ) : (t j).val = (k j : ℝ)/B^2 :=
    clock_eq hT.le hb ((ticks_le v j).trans_eq hv)
  have size (j : ℕ) (hj : j < v.length) : stepSize t j = v[j].1/B^2 := by
    rw [stepSize,hclock,hclock]
    unfold k
    rw [List.take_succ_eq_append_getElem hj,ticks_append,
      show ticks [v[j]] = v[j].1 by simp [ticks],Nat.cast_add]
    ring
  have hpart (j : ℕ) (hj : j < v.length) : stepSize t j ≤ 1/B^2 := by
    rw [size _ hj]
    exact div_le_div_of_nonneg_right (by exact_mod_cast single Q U ht i w v[j] (List.getElem_mem hj))
      (sq_nonneg _)
  have htr := hp T hT.le B hB i w
  refine ⟨v.length,t,id,z,y,1/B^2,records Q U b B i x w,?_,?_⟩
  · refine ⟨?_,?_,fun _ _ => le_rfl,?_,hx,?_⟩
    · rw [hclock]
      simp [k,ticks]
    · intro j hj
      change (t j).val ≤ (t (j+1)).val
      rw [← sub_nonneg]
      change 0 ≤ stepSize t j
      rw [size _ hj]
      positivity
    · simp [z,total]
    · intro j hj
      rw [size _ hj]
      simp only [y,z,id_eq,List.take_succ_eq_append_getElem hj,List.foldl_append,List.foldl_cons,
        List.foldl_nil,applyPart,step,total_append,show total [v[j]] = v[j].2 by simp [total],
         smul_add,add_sub_cancel_left]
  · refine ⟨htr.nn,htr.time_le.trans hL'',hpart,?_,?_,fun r s hs => (htr.osc r s hs).trans hL''⟩
    · simpa only [t,k,List.take_length,hv] using htr.end_le
    · intro j hj
      refine (dist_triangle _ (readUse Q Y X i B w (k j)) _).trans
        ((add_le_add ?_ (htr.drive (k j) ((ticks_le v j).trans_eq hv))).trans hL')
      rw [readUse,dist_smul₀,Real.norm_of_nonneg (inv_nonneg.mpr hb.le),div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (h i w j hj) (by positivity)

end Parts
end RenewableSelfRevision.NonlinearBlock
