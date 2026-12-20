import RenewableSelfRevision.Supply.Apparatus

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw Matrix Sparse
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] (D : Drive S E)
  {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1) {M : ℕ} {i j : Site S M}

theorem init_bound (hy : i.1 = j.1) (n : ℕ) :
    survival (D.flush M δ hd).matrix (dirac i) n ≤ (D.v/D.b)^M *
      survival (D.flush M δ hd).matrix (dirac j) n := by
  rw [D.scalar_eq,D.scalar_eq,←D.draw_mul,hy]
  refine D.draw_le hd _ fun w _ _ => ?_
  have hl : 0+i.2.val ≤ M+j.2.val := by have := i.2.isLt; omega
  have hh := (leads (Nat.zero_le M) hl le_rfl (affordable M i.2.val w)).1
  simp only [zero_add] at hh
  refine (D.pay_mono n hh).trans_eq ?_
  rw [pay,pay,pow_add]
  ring

theorem init_root (hy : i.1 = j.1) :
    peak (D.flush M δ hd).matrix (dirac i) ≤ peak (D.flush M δ hd).matrix (dirac j) := by
  let c := (D.v/D.b)^M
  have hc : 0 < c := pow_pos (div_pos D.powered D.blind) _
  let K := (D.flush M δ hd).matrix
  have hn : NN K := (D.flush M δ hd).nn
  have hs (i : Site S M) (n : ℕ) : 0 ≤ survival K (dirac i) n :=
    sum_nonneg fun j _ => mul_nonneg (dirac_nn i j)
      (positive.vec (pow_nn hn _) (show (0:Site S M → ℝ) ≤ 1 from fun _ => zero_le_one) j)
  have hc' : Tendsto (fun n : ℕ => c^(1/(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=c)).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hc.ne')
  have hu := hc'.mul (roots hn (dirac_nn j))
  rw [one_mul] at hu
  refine le_of_tendsto_of_tendsto (roots hn (dirac_nn i)) hu (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [←mul_rpow hc.le (hs j _)]
  exact rpow_le_rpow (hs i _) (D.init_bound hd hy n) (by positivity)

theorem one_jump {e : E} (hs : D.src e=i.1) :
    ∃ j, edge (D.flush M δ hd).matrix i j ∧ j.1 = D.dst e := by
  have hh : 0 < ((D.flush M δ hd).matrix *ᵥ contract M (dirac (D.dst e))) i := by
    rw [D.flush_sum]
    have hn (k : Site S M) : 0 ≤ contract M (dirac (D.dst e)) k := dirac_nn _ _
    apply (sum_pos_iff_of_nonneg (fun a _ => by
      split
      · exact mul_nonneg (D.menu.pos _).le (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hd.2) (hn _)) (mul_nonneg hd.1 (hn _)))
      exact le_rfl)).mpr
    refine ⟨e,mem_univ _,?_⟩
    rw [if_pos hs]
    simpa [contract,dirac,landing,clear] using D.menu.pos (active i,e)
  obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg (fun j _ =>
    mul_nonneg ((D.flush M δ hd).nn i j) (show 0 ≤ contract M (dirac (D.dst e)) j from
      dirac_nn _ _))).mp hh
  exact ⟨j,pos_of_mul_pos_left hj (dirac_nn _ _),by
    by_contra h
    simp [contract,dirac,Ne.symm h] at hj⟩

theorem any_mode (i : Site S M) (s : S) :
    ∃ j, reach (D.flush M δ hd).matrix i j ∧ j.1 = s := by
  have hh := D.toGraph.steps i.1 s (D.irr.reach _ _)
  induction hh with
  | refl => exact ⟨i,.refl,rfl⟩
  | tail _ h ih =>
    obtain ⟨e,hs,rfl⟩ := h
    obtain ⟨j,hj,hj'⟩ := ih
    obtain ⟨k,hk,hk'⟩ := D.one_jump hd (hs.trans hj'.symm)
    exact ⟨k,hj.tail hk,hk'⟩

theorem any_initial (i : Site S M) :
    peak (D.flush M δ hd).matrix (dirac i) = rho (D.flush M δ hd).matrix := by
  let K := (D.flush M δ hd).matrix
  apply le_antisymm
  · rcases (peak_spec K (dirac i)).1 with hz|⟨j,_,he⟩
    · exact hz.trans_le (peak_nn _ _)
    exact he.symm.trans_le (root_le (Supply.full ..))
  rcases (peak_spec K 1).1 with hz|⟨j,_,he⟩
  · exact hz.trans_le (peak_nn _ _)
  obtain ⟨k,hk,hk'⟩ := D.any_mode hd i j.1
  have hh : Sparse.active K (dirac j) j := ⟨j,by simp [dirac],.refl⟩
  refine he.symm.trans_le ((root_le hh).trans ((D.init_root hd hk'.symm).trans ?_))
  rcases (peak_spec K (dirac k)).1 with hz|⟨l,⟨m,hm,hl⟩,he⟩
  · exact hz.trans_le (peak_nn ..)
  have he' : k = m := by by_contra hn; simp [dirac,hn] at hm
  subst m
  exact he.symm.trans_le (root_le ⟨i,by simp [dirac],hk.trans hl⟩)

end RenewableSelfRevision.Supply.Drive
